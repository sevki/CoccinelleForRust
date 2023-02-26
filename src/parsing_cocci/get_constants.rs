/*
(*
 * This file is part of Coccinelle, licensed under the terms of the GPL v2.
 * See copyright.txt in the Coccinelle source code for more information.
 * The Coccinelle source code can be obtained at http://coccinelle.lip6.fr
 *)

(* Issues:

1.  If a rule X depends on a rule Y (in a positive way), then we can ignore
    the constants in X.

2.  If a rule X contains a metavariable that is not under a disjunction and
    that is inherited from rule Y, then we can ignore the constants in X.

3.  If a rule contains a constant x in + code then subsequent rules that
    have it in - or context should not include it in their list of required
    constants.
*)

(* This doesn't do the . -> trick of get_constants for record fields, as
    that does not fit well with the recursive structure.  It was not clear
    that that was completely safe either, although eg putting a newline
    after the . or -> is probably unusual. *)
*/

use regex::Regex;
use std::collections::BTreeSet;
use super::parse_cocci::Rule;
use super::wrap::{MetaVar, Rnode};
use crate::{syntaxerror,commons};
use parser::SyntaxKind;

type Tag = SyntaxKind;

// -----------------------------------------------------------------------
// This phase collects everything.  One can then filter out what it not
// wanted

// True means nothing was found
// False should never drift to the top, it is the neutral element of or
// and an or is never empty

#[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone)]
pub enum Combine<'a> {
    True,
    False,
    Elem(&'a str),
    And(Box<BTreeSet<Combine<'a>>>),
    Or(Box<BTreeSet<Combine<'a>>>),
    Not(Box<Combine<'a>>),
}
use Combine::*;

pub struct CombineIterator<'c, 's> {
    stack: Vec<&'c Combine<'s>>
}

impl<'c, 's> Iterator for CombineIterator<'c, 's> {
    type Item = &'c Combine<'s>;

    fn next(&mut self) -> Option<Self::Item> {
	let result = self.stack.pop();
	if let Some(item) = result {
	    match item {
		And(l) | Or(l) => self.stack.extend(l.iter()),
		Not(e) => self.stack.push(e),
		_ => ()
	    }
	}
	result
    }
}

impl<'c, 's> IntoIterator for &'c Combine<'s> {
    type Item = &'c Combine<'s>;
    type IntoIter = CombineIterator<'c, 's>;

    fn into_iter(self) -> Self::IntoIter {
	CombineIterator { stack: Vec::from([self]) }
    }
}

static false_on_top_err: &str =
    "No rules apply.  Perhaps your semantic patch doesn't contain any +/-/* code, or you have a failed dependency.";

struct SeparatedList<'a, Iterable, Item: std::fmt::Display>
where &'a Iterable: std::iter::IntoIterator<Item=Item>
{
    sep: &'a str,
    iterable: &'a Iterable,
}

impl<'a, Iterable, Item: std::fmt::Display> std::fmt::Display
    for SeparatedList<'a, Iterable, Item>
where &'a Iterable: std::iter::IntoIterator<Item=Item>
{
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
	let mut iter = self.iterable.into_iter();
	if let Some(first) = iter.next() {
	    first.fmt(f);
	    for item in iter {
		self.sep.fmt(f);
		item.fmt(f);
	    }
	}
	Ok(())
    }
}

fn separated_list<'a, Iterable, Item: std::fmt::Display>(
    sep: &'a str, iterable: &'a Iterable) -> SeparatedList<'a, Iterable, Item>
where &'a Iterable: std::iter::IntoIterator<Item=Item>
{
    SeparatedList { sep, iterable }
}

impl<'a> std::fmt::Display for Combine<'a> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
	match self {
            And(l) => write!(f, "({})", separated_list(" & ", &**l)),
            Or(l) => write!(f, "({})", separated_list(" | ", &**l)),
            Not(x) => write!(f, "!({})", x),
            Elem(x) => x.fmt(f),
            False => write!(f, "false"),
            True => write!(f, "true")
	}
    }
}

fn dep2c<'a> (dep: &Combine<'a>) -> String {
    dep.to_string()
}

// -------------------------------------------------------------------------
// interpretation for use with grep
// grep only does or

fn interpret_grep<'a>(strict: bool, x: &Combine<'a>) -> Option<BTreeSet<&'a str>> {
    if let True = x {
	return None;
    };
    let mut collected = BTreeSet::new();
    for cmb in x {
        match cmb {
            Elem(x) => { collected.insert(*x); }
            Not(_) => syntaxerror!(0, "not unexpected in grep arg"),
            And(_) | Or(_) => (),
            True =>
                if strict {
                    syntaxerror!(0, "True should not be in the final result")
                }
                else {
                    collected.insert("True");
                },
            False =>
                if strict {
                    syntaxerror!(0, false_on_top_err)
                }
                else {
                    collected.insert("False");
                }
        }
    }
    Some(collected)
}

// -------------------------------------------------------------------------
// interpretation for use with git grep

// convert to cnf, give up if the result is too complex
static max_cnf: usize = 5;

type CNF<'a> = BTreeSet<BTreeSet<&'a str>>;

fn big_and<'a, I: IntoIterator<Item=BTreeSet<&'a str>>>(iter: I) -> CNF<'a> {
    let mut res = BTreeSet::new();
    for x in iter {
        if !(res.iter().any(|y| x.is_subset(y))) {
            res.insert(x);
        }
    }
    res
}

fn mk_false<'a>() -> CNF<'a> {
    BTreeSet::from([BTreeSet::new()])
}

fn cnf<'a> (strict: bool, dep: &Combine<'a>) -> Result<CNF<'a>,()> {
    match dep {
        Elem(x) => Ok(BTreeSet::from([BTreeSet::from([*x])])),
        Not(_) => syntaxerror!(0, "not unexpected in coccigrep arg"),
        And(l) => {
            if l.is_empty() {
                syntaxerror!(0, "and should not be empty")
            }
	    let l: Vec<CNF<'a>> = l.iter().map(|x| cnf(strict, x)).collect::<Result<_, _>>()?;
            Ok(big_and(l.into_iter().flatten()))
        }
        Or(l) => {
            let ors: Vec<CNF<'a>> = l.iter().map(|x| cnf(strict, x)).collect::<Result<_, _>>()?;
            let icount = ors.iter().filter(|x| x.len() > 1).take(max_cnf + 1).count();
            if icount > max_cnf {
                Err(())
            }
            else {
		Ok(ors.into_iter().reduce(|acc, cur| {
		    big_and(cur.iter()
			.flat_map(|x| {
                            acc.iter().map(|y| {
				x.union(&y).cloned().collect()
                            })
			}))
		}).unwrap_or_else(mk_false))
            }
        }
        True => Ok(BTreeSet::new()),
        False => {
            if strict {
                syntaxerror!(0, false_on_top_err)
            }
            else {
                Ok(mk_false())
            }
        }
    }
}

fn optimize<'a> (l : BTreeSet<BTreeSet<&'a str>>) -> BTreeSet<BTreeSet<&'a str>> {
    let mut l: Vec<_> = l.into_iter().map(|x| (x.len(), x)).collect();
    l.sort();
    l.reverse();
    big_and(l.into_iter().map(|(_,x)| x))
}

fn atoms<'a> (dep: &Combine<'a>) -> BTreeSet<&'a str> {
    let mut acc = BTreeSet::new();
    for dep in dep {
        match dep {
            Elem(x) => { acc.insert(x.clone()); }
            Not(_) => syntaxerror!(0, "not unexpected in atoms"),
            And(_) | Or(_) | True | False => ()
        }
    }
    acc
}

fn wordify<'a>(x: &'a &str) -> String {
        format!("\\b{}\\b", x.to_string())
}

fn orify<'a>(l: &BTreeSet<&'a str>) -> Regex {
    let list: Vec<String> = l.iter().map(wordify).collect();
    let str = format!("{}", separated_list(" \\| ", &list));
    Regex::new(str.as_str()).unwrap()
}

fn interpret_cocci_git_grep<'a> (strict: bool, x: &Combine<'a>) ->
    Option<(Regex, Vec<Regex>, Vec<String>)> {
    match x {
        True => None,
        False if strict => syntaxerror!(0, false_on_top_err),
        _ => { // allow use of ?
            let res: Result<(Regex, Vec<Regex>, Vec<String>), ()> = (|| {
                let res1: Regex = orify(&atoms(&x)); // all atoms
                let res = cnf(strict, x)?;
                let res = optimize(res);
 // Must fix!!! let res = Cocci_grep.split res;
                let res2: Vec<Regex> = res.iter().map(orify).collect(); // atoms in conjunction
                let res3: Vec<String> =
                    res.iter().map(|x| {
                                   let x : Vec<String> =
                                       x.iter().map(|x| x.to_string()).collect();
                                   format!("\\( -e {} \\)", x.join(" -e ")) }).collect();
                Ok((res1,res2,res3))
            })();
	    res.ok()
        }
    }
}

// -------------------------------------------------------------------------

fn interpret_idutils<'a>(dep: Combine<'a>) -> Option<Combine<'a>> {
    match dep {
        True => None,
        x => Some(x)
    }
}

// -------------------------------------------------------------------------

fn foldors<'a>(start: Combine<'a>, ors: BTreeSet<Combine<'a>>) -> Combine<'a> {
    ors.into_iter().fold(start, build_or)
}

fn build_and<'a>(x: Combine<'a>, y: Combine<'a>) -> Combine<'a> {
    if x == y {
        x
    }
    else {
        match (x,y) {
            (True,x) | (x,True) => x,
            (False,_x) | (_x,False) => False,
            (And(l1),And(l2)) => And(Box::new(l1.union(&*l2).cloned().collect())),
            (x,Or(l)) if l.contains(&x) => x,
            (Or(l),x) if l.contains(&x) => x,
            (Or(l1),Or(l2)) if !(l1.intersection(&*l2).count() == 0) => {
                let inner =
                    build_and
                        (foldors(False, l1.difference(&*l2).cloned().collect()),
                         foldors(False, l2.difference(&*l1).cloned().collect()));
                foldors(inner, l1.intersection(&*l2).cloned().collect())
            }
            (x,And(l)) | (And(l),x) => {
                if l.contains(&x) {
                    And(l)
                }
                else {
                    let mut others: BTreeSet<Combine<'a>> =
                        l.into_iter().filter(|y| {if let Or(l) = y { !l.contains(&x) } else { true }}).collect();
                    others.insert(x);
                    And(Box::new(others))
                }
            }
            (x,y) => And(Box::new(BTreeSet::from([x,y])))
        }
    }
}

fn foldands<'a>(start: Combine<'a>, ands: BTreeSet<Combine<'a>>) -> Combine<'a> {
    ands.into_iter().fold(start, build_and)
}

fn build_or<'a>(x: Combine<'a>, y: Combine<'a>) -> Combine<'a> {
    if x == y {
        x
    }
    else {
        match (x,y) {
            (True,_x) | (_x,True) => True,
            (False,x) | (x,False) => x,
            (Or(l1),Or(l2)) => Or(Box::new(l1.union(&*l2).cloned().collect())),
            (x,And(l)) if l.contains(&x) => x,
            (And(l),x) if l.contains(&x) => x,
            (And(l1),And(l2)) if !(l1.intersection(&*l2).count() == 0) => {
                let inner =
                    build_or
                        (foldands(True, l1.difference(&*l2).cloned().collect()),
                         foldands(True, l2.difference(&*l1).cloned().collect()));
                foldands(inner, l1.intersection(&*l2).cloned().collect())
            }
            (x,Or(l)) | (Or(l),x) => {
                if l.contains(&x) {
                    Or(l)
                }
                else {
                    let mut others: BTreeSet<Combine<'a>> =
                        l.into_iter().filter(|y| {if let And(l) = y { !l.contains(&x) } else { true }}).collect();
                    others.insert(x);
                    Or(Box::new(others))
                }
            }
            (x,y) => Or(Box::new(BTreeSet::from([x,y])))
        }
    }
}

fn keep(x: &String) -> Combine<'_> { Elem(x) }
fn drop(_: &String) -> Combine<'_> { True }

fn find_constants<'a>(rule: &'a Rule) -> BTreeSet<&'a str> {
    let mut res : BTreeSet<&'a str> = BTreeSet::new();
    let mut work = |node: &'a Rnode| {
        if node.astnode.kind() == Tag::PATH_EXPR
            && node.wrapper.metavar != MetaVar::NoMeta {
	    res.insert(node.astnode.as_token().unwrap().text());
        }
    };
    commons::util::worktree_pure(&rule.patch.minus, &mut work);
    res
}
