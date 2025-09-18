import re

IDENT_RX = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')

def _split_quoted(tok: str):
    t = tok.strip()
    if len(t) >= 2 and (t[0] == t[-1] == '"' or t[0] == t[-1] == "'"):
        return t[1:-1], t  # (inner, raw-with-quotes)
    return None

def _classify(tok: str):
    lit = _split_quoted(tok)
    if lit is not None:
        inner, raw = lit
        return {'kind': 'str', 'inner': inner, 'raw': raw}
    name = tok.strip()
    if IDENT_RX.match(name):
        return {'kind': 'ident', 'name': name, 'raw': name}
    return {'kind': 'other', 'raw': tok.strip()}  # expressions, paths, calls, etc.

def _parse_args(tokens):
    positional, named = [], {}
    for s in tokens:
        s = s.strip()
        if '=' in s:
            k, v = s.split('=', 1)
            named[k.strip()] = _classify(v)
        else:
            positional.append(_classify(s))
    return positional, named

def _escape_braces(s: str) -> str:
    return s.replace('{', '{{').replace('}', '}}')

def _scan_has_indexed(fmt: str) -> bool:
    i, n = 0, len(fmt)
    while i < n:
        if i+1 < n and fmt[i] == '{' and fmt[i+1] == '{':
            i += 2; continue
        if i+1 < n and fmt[i] == '}' and fmt[i+1] == '}':
            i += 2; continue
        if fmt[i] == '{':
            j = fmt.find('}', i+1)
            if j == -1: break
            inner = fmt[i+1:j]
            m = re.match(r'([^:]*)(:.*)?$', inner)
            arg = (m.group(1) or '')
            if arg.isdigit(): return True
            i = j+1
        else:
            i += 1
    return False

def convert_no_promotion(parts):
    """
    Returns (fmt_out, remaining_args_list_as_strings).

    Rules:
    - No generated names, no added named args.
    - Only consume a positional arg when we turned '{}' into a captured ident
      or inlined a spec-less string literal.
    - Numeric placeholders -> do not consume/remove positional args at all.
    """
    if not parts:
        raise ValueError("Need at least the format string token.")
    fmt_tok = parts[0]
    lit = _split_quoted(fmt_tok)
    if lit is None:
        raise ValueError('First token must be a quoted string literal, e.g. \'"{}"\'')

    fmt = lit[0]
    positional, named = _parse_args(parts[1:])

    out = []
    consumed_pos = [False] * len(positional)
    consumed_named_keys = set()

    has_indexed = _scan_has_indexed(fmt)
    pos_i = 0
    i, n = 0, len(fmt)

    def use_ident(name: str, spec: str) -> str:
        return '{' + name + spec + '}'

    while i < n:
        c = fmt[i]
        if i+1 < n and c == '{' and fmt[i+1] == '{':
            out.append('{{'); i += 2; continue
        if i+1 < n and c == '}' and fmt[i+1] == '}':
            out.append('}}'); i += 2; continue

        if c == '{':
            j = fmt.find('}', i+1)
            if j == -1:
                out.append(fmt[i:]); break

            inner = fmt[i+1:j]
            m = re.match(r'([^:]*)(:.*)?$', inner)
            arg = (m.group(1) or '')
            spec = (m.group(2) or '')

            repl = '{' + inner + '}'

            if arg == '':
                if pos_i < len(positional):
                    tok = positional[pos_i]
                    if tok['kind'] == 'ident' and not has_indexed:
                        repl = use_ident(tok['name'], spec)
                        consumed_pos[pos_i] = True
                    elif tok['kind'] == 'str':
                        if spec == '' and not has_indexed:
                            repl = _escape_braces(tok['inner'])
                            consumed_pos[pos_i] = True
                        else:
                            pass
                    else:
                        pass
                pos_i += 1
            elif arg.isdigit():
                pass
            elif IDENT_RX.match(arg):
                if arg in named:
                    v = named[arg]
                    if v['kind'] == 'ident':
                        repl = use_ident(v['name'], spec)
                        consumed_named_keys.add(arg)
                    elif v['kind'] == 'str':
                        if spec == '':
                            repl = _escape_braces(v['inner'])
                            consumed_named_keys.add(arg)
                        else:
                            pass
                    else:
                        pass
                else:
                    repl = use_ident(arg, spec)

            out.append(repl)
            i = j + 1
        else:
            out.append(c); i += 1

    fmt_out = ''.join(out)

    remaining = []
    for used, tok in zip(consumed_pos, positional):
        if not used:
            remaining.append(tok['raw'])
    for k, v in named.items():
        if k not in consumed_named_keys:
            remaining.append(f"{k} = {v['raw']}")
    return fmt_out, remaining

def _canonical_original_args(tokens):
    """Build args list in the same canonical order used by convert_no_promotion."""
    pos, named = _parse_args(tokens)
    lst = [tok['raw'] for tok in pos]
    lst.extend([f"{k} = {v['raw']}" for k, v in named.items()])
    return lst

def to_eprintln(parts, *, unchanged=None):
    """
    Convert; if:
      - the macro doesn't start with a string literal, OR
      - the result is identical to the original (fmt + args),
    return the `unchanged` sentinel (default None). Otherwise return the transformed string.
    """
    if not parts:
        return unchanged

    lit = _split_quoted(parts[0])
    if lit is None:
        # Starts without a string literal (e.g., eprintln!(expr, ...))
        return unchanged

    fmt_out, rest = convert_no_promotion(parts)
    orig_fmt = lit[0]
    orig_args = _canonical_original_args(parts[1:])

    if fmt_out == orig_fmt and rest == orig_args:
        return unchanged  # nothing changed

    args = (", " + ", ".join(rest)) if rest else ""
    return f'"{fmt_out}"{args}'
