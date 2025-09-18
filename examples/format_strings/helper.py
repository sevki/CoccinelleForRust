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

    # For building the result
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
        # escaped braces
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

            repl = '{' + inner + '}'  # default: keep as-is

            if arg == '':  # "{}" -> next positional
                if pos_i < len(positional):
                    tok = positional[pos_i]
                    if tok['kind'] == 'ident' and not has_indexed:
                        repl = use_ident(tok['name'], spec)
                        consumed_pos[pos_i] = True
                    elif tok['kind'] == 'str':
                        if spec == '' and not has_indexed:
                            # inline only when no spec and no indexed placeholders exist
                            repl = _escape_braces(tok['inner'])
                            consumed_pos[pos_i] = True
                        else:
                            # keep placeholder and keep arg
                            pass
                    else:
                        # expression etc.: leave placeholder, keep arg
                        pass
                pos_i += 1  # "{}" always advances consumption order
            elif arg.isdigit():
                # Leave explicit indices untouched (no conversion/removal)
                pass
            elif IDENT_RX.match(arg):
                # "{name}" with optional mapping "name = value"
                if arg in named:
                    v = named[arg]
                    if v['kind'] == 'ident':
                        # safe: captured ident (named args don't affect positional indexing)
                        repl = use_ident(v['name'], spec)
                        consumed_named_keys.add(arg)
                    elif v['kind'] == 'str':
                        if spec == '':
                            repl = _escape_braces(v['inner'])
                            consumed_named_keys.add(arg)
                        else:
                            # has spec -> keep placeholder and keep named mapping
                            pass
                    else:
                        # expression -> keep placeholder and named mapping
                        pass
                else:
                    # already captured in the literal
                    repl = use_ident(arg, spec)
            # else: complex inside braces -> leave as-is

            out.append(repl)
            i = j + 1
        else:
            out.append(c); i += 1

    fmt_out = ''.join(out)

    # Build remaining args list: all unconsumed positionals in original order
    remaining = []
    for used, tok in zip(consumed_pos, positional):
        if not used:
            remaining.append(tok['raw'])
    # plus any unconsumed named pairs in original textual form
    for k, v in named.items():
        if k not in consumed_named_keys:
            remaining.append(f"{k} = {v['raw']}")
    return fmt_out, remaining

def to_eprintln(parts):
    fmt, rest = convert_no_promotion(parts)
    args = (", " + ", ".join(rest)) if rest else ""
    # quote the format string
    return f'"{fmt}"{args}'
