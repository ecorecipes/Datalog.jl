# Character-level UTF-8 lexer and recursive-descent parser for Datalog programs and queries.

@enum _TokKind begin
    TOK_IDENT
    TOK_VAR
    TOK_WILDCARD
    TOK_STRING
    TOK_INT
    TOK_FLOAT
    TOK_LPAREN
    TOK_RPAREN
    TOK_COMMA
    TOK_DOT
    TOK_NECK
    TOK_QUERY
    TOK_NAF
    TOK_NEQ
    TOK_EQ
    TOK_LE
    TOK_LT
    TOK_GE
    TOK_GT
    TOK_EOF
end

struct _Token
    kind::_TokKind
    text::String
    line::Int
end

@inline function _is_ident_start(c::Char)::Bool
    return ('a' <= c <= 'z') || ('A' <= c <= 'Z') || c == '_'
end

@inline function _is_ident_cont(c::Char)::Bool
    return _is_ident_start(c) || ('0' <= c <= '9')
end

@inline function _is_ascii_digit(c::Char)::Bool
    return '0' <= c <= '9'
end

function _line_snippet(lines::Vector{SubString{String}}, line::Int)::String
    1 <= line <= length(lines) || return ""
    return String(strip(lines[line]))
end

function _tokenize(src::String, lines::Vector{SubString{String}})::Vector{_Token}
    tokens = _Token[]
    i = firstindex(src)
    last_i = lastindex(src)
    line = 1

    while i <= last_i
        c = src[i]

        # Whitespace
        if c == ' ' || c == '\t' || c == '\r'
            i = nextind(src, i)
            continue
        elseif c == '\n'
            line += 1
            i = nextind(src, i)
            continue
        end

        # Line comments: % ... or # ...
        if c == '%' || c == '#'
            i = nextind(src, i)
            while i <= last_i && src[i] != '\n'
                i = nextind(src, i)
            end
            continue
        end

        # Single-character delimiters
        if c == '('
            push!(tokens, _Token(TOK_LPAREN, "(", line))
            i = nextind(src, i)
            continue
        elseif c == ')'
            push!(tokens, _Token(TOK_RPAREN, ")", line))
            i = nextind(src, i)
            continue
        elseif c == ','
            push!(tokens, _Token(TOK_COMMA, ",", line))
            i = nextind(src, i)
            continue
        elseif c == '.'
            push!(tokens, _Token(TOK_DOT, ".", line))
            i = nextind(src, i)
            continue
        end

        # Multi-character operators
        if c == ':'
            ni = nextind(src, i)
            if ni <= last_i && src[ni] == '-'
                push!(tokens, _Token(TOK_NECK, ":-", line))
                i = nextind(src, ni)
                continue
            end
            throw(
                DatalogParseError(
                    "Unexpected ':' (expected ':-')", line, _line_snippet(lines, line)
                )
            )
        elseif c == '?'
            ni = nextind(src, i)
            if ni <= last_i && src[ni] == '-'
                push!(tokens, _Token(TOK_QUERY, "?-", line))
                i = nextind(src, ni)
                continue
            elseif ni <= last_i && _is_ident_start(src[ni])
                # Optional ?var variable syntax
                start_v = ni
                j = ni
                while j <= last_i && _is_ident_cont(src[j])
                    j = nextind(src, j)
                end
                vname = src[start_v:prevind(src, j)]
                push!(tokens, _Token(TOK_VAR, vname, line))
                i = j
                continue
            end
            throw(
                DatalogParseError(
                    "Unexpected '?'", line, _line_snippet(lines, line)
                )
            )
        elseif c == '\\'
            ni = nextind(src, i)
            if ni <= last_i && src[ni] == '+'
                push!(tokens, _Token(TOK_NAF, "\\+", line))
                i = nextind(src, ni)
                continue
            elseif ni <= last_i && src[ni] == '='
                nni = nextind(src, ni)
                if nni <= last_i && src[nni] == '='
                    push!(tokens, _Token(TOK_NEQ, "\\==", line))
                    i = nextind(src, nni)
                    continue
                else
                    push!(tokens, _Token(TOK_NEQ, "\\=", line))
                    i = nextind(src, ni)
                    continue
                end
            end
            throw(
                DatalogParseError(
                    "Unexpected '\\' (expected '\\+' or '\\==')",
                    line,
                    _line_snippet(lines, line),
                )
            )
        elseif c == '!'
            ni = nextind(src, i)
            if ni <= last_i && src[ni] == '='
                push!(tokens, _Token(TOK_NEQ, "!=", line))
                i = nextind(src, ni)
                continue
            end
            throw(
                DatalogParseError(
                    "Unexpected '!' (expected '!=')", line, _line_snippet(lines, line)
                )
            )
        elseif c == '='
            ni = nextind(src, i)
            if ni <= last_i && src[ni] == '='
                push!(tokens, _Token(TOK_EQ, "==", line))
                i = nextind(src, ni)
                continue
            end
            push!(tokens, _Token(TOK_EQ, "=", line))
            i = ni
            continue
        elseif c == '<'
            ni = nextind(src, i)
            if ni <= last_i && src[ni] == '='
                push!(tokens, _Token(TOK_LE, "<=", line))
                i = nextind(src, ni)
                continue
            end
            push!(tokens, _Token(TOK_LT, "<", line))
            i = ni
            continue
        elseif c == '>'
            ni = nextind(src, i)
            if ni <= last_i && src[ni] == '='
                push!(tokens, _Token(TOK_GE, ">=", line))
                i = nextind(src, ni)
                continue
            end
            push!(tokens, _Token(TOK_GT, ">", line))
            i = ni
            continue
        end

        # Quoted strings: "..." or '...'
        if c == '"' || c == '\''
            quote_char = c
            start_line = line
            buf = IOBuffer()
            i = nextind(src, i)
            closed = false
            while i <= last_i
                ch = src[i]
                if ch == '\\'
                    ni = nextind(src, i)
                    ni > last_i && throw(
                        DatalogParseError(
                            "Unterminated escape sequence in string literal",
                            start_line,
                            _line_snippet(lines, start_line),
                        )
                    )
                    esc = src[ni]
                    if esc == 'n'
                        write(buf, '\n')
                    elseif esc == 't'
                        write(buf, '\t')
                    elseif esc == 'r'
                        write(buf, '\r')
                    elseif esc == '\\'
                        write(buf, '\\')
                    elseif esc == '"'
                        write(buf, '"')
                    elseif esc == '\''
                        write(buf, '\'')
                    else
                        write(buf, esc)
                    end
                    i = nextind(src, ni)
                elseif ch == quote_char
                    closed = true
                    i = nextind(src, i)
                    break
                else
                    ch == '\n' && (line += 1)
                    write(buf, ch)
                    i = nextind(src, i)
                end
            end
            closed || throw(
                DatalogParseError(
                    "Unterminated string literal",
                    start_line,
                    _line_snippet(lines, start_line),
                )
            )
            push!(tokens, _Token(TOK_STRING, String(take!(buf)), start_line))
            continue
        end

        # Numbers: optional leading '-' or '+' followed by digit
        if _is_ascii_digit(c) || (
                (c == '-' || c == '+') &&
                    nextind(src, i) <= last_i &&
                    _is_ascii_digit(src[nextind(src, i)])
            )
            start_i = i
            is_float = false
            if c == '-' || c == '+'
                i = nextind(src, i)
            end
            while i <= last_i && _is_ascii_digit(src[i])
                i = nextind(src, i)
            end
            # Decimal point ONLY when followed immediately by a digit
            if i <= last_i && src[i] == '.'
                ni = nextind(src, i)
                if ni <= last_i && _is_ascii_digit(src[ni])
                    is_float = true
                    i = ni
                    while i <= last_i && _is_ascii_digit(src[i])
                        i = nextind(src, i)
                    end
                end
            end
            # Optional scientific exponent [eE][+-]?digits
            if i <= last_i && (src[i] == 'e' || src[i] == 'E')
                ei = nextind(src, i)
                if ei <= last_i && (src[ei] == '+' || src[ei] == '-')
                    ei = nextind(src, ei)
                end
                if ei <= last_i && _is_ascii_digit(src[ei])
                    is_float = true
                    i = ei
                    while i <= last_i && _is_ascii_digit(src[i])
                        i = nextind(src, i)
                    end
                end
            end
            lexeme = src[start_i:prevind(src, i)]
            push!(tokens, _Token(is_float ? TOK_FLOAT : TOK_INT, lexeme, line))
            continue
        end

        # Identifiers, variables, wildcards
        if _is_ident_start(c)
            start_i = i
            i = nextind(src, i)
            while i <= last_i && _is_ident_cont(src[i])
                i = nextind(src, i)
            end
            lexeme = src[start_i:prevind(src, i)]
            if lexeme == "_"
                push!(tokens, _Token(TOK_WILDCARD, lexeme, line))
            elseif ('A' <= c <= 'Z') || c == '_'
                push!(tokens, _Token(TOK_VAR, lexeme, line))
            else
                push!(tokens, _Token(TOK_IDENT, lexeme, line))
            end
            continue
        end

        throw(
            DatalogParseError(
                "Unexpected character '$(c)'", line, _line_snippet(lines, line)
            )
        )
    end

    push!(tokens, _Token(TOK_EOF, "", line))
    return tokens
end

# ─── Recursive-Descent Parser State ───────────────────────────────────────────

mutable struct _ParserState
    tokens::Vector{_Token}
    pos::Int
    lines::Vector{SubString{String}}
end

@inline _cur(p::_ParserState)::_Token = p.tokens[p.pos]

@inline function _peek(p::_ParserState, offset::Int = 1)::_Token
    idx = p.pos + offset
    return idx <= length(p.tokens) ? p.tokens[idx] : p.tokens[end]
end

@inline function _advance!(p::_ParserState)::_Token
    tok = p.tokens[p.pos]
    p.pos < length(p.tokens) && (p.pos += 1)
    return tok
end

function _parse_error(p::_ParserState, msg::String, tok::_Token = _cur(p))
    throw(DatalogParseError(msg, tok.line, _line_snippet(p.lines, tok.line)))
end

function _expect!(p::_ParserState, kind::_TokKind, expected_desc::String)::_Token
    tok = _cur(p)
    tok.kind == kind || _parse_error(
        p, "Expected $(expected_desc), got '$(isempty(tok.text) ? "end of input" : tok.text)'", tok
    )
    return _advance!(p)
end

@inline function _is_comparison_tok(kind::_TokKind)::Bool
    return kind == TOK_NEQ || kind == TOK_EQ || kind == TOK_LT ||
        kind == TOK_LE || kind == TOK_GT || kind == TOK_GE
end

function _tok_to_constraint_op(kind::_TokKind)::Symbol
    if kind == TOK_NEQ
        return :!=
    elseif kind == TOK_EQ
        return :(==)
    elseif kind == TOK_LT
        return :<
    elseif kind == TOK_LE
        return :<=
    elseif kind == TOK_GT
        return :>
    elseif kind == TOK_GE
        return :>=
    end
    return :!=
end

function _parse_term!(p::_ParserState)::AbstractDatalogTerm
    tok = _cur(p)
    if tok.kind == TOK_VAR
        _advance!(p)
        return Var(Symbol(tok.text))
    elseif tok.kind == TOK_WILDCARD
        _advance!(p)
        return Wildcard()
    elseif tok.kind == TOK_IDENT
        _advance!(p)
        if tok.text == "true"
            return Const(true)
        elseif tok.text == "false"
            return Const(false)
        else
            return Const(Symbol(tok.text))
        end
    elseif tok.kind == TOK_STRING
        _advance!(p)
        return Const(tok.text)
    elseif tok.kind == TOK_INT
        _advance!(p)
        val = tryparse(Int, tok.text)
        val === nothing && _parse_error(p, "Invalid integer literal '$(tok.text)'", tok)
        return Const(val)
    elseif tok.kind == TOK_FLOAT
        _advance!(p)
        val = tryparse(Float64, tok.text)
        val === nothing && _parse_error(p, "Invalid float literal '$(tok.text)'", tok)
        return Const(val)
    end
    _parse_error(
        p,
        "Expected term (constant, variable, or '_'), got '$(isempty(tok.text) ? "end of input" : tok.text)'",
        tok,
    )
end

function _parse_positive_atom!(p::_ParserState)::Atom
    pred_tok = _expect!(p, TOK_IDENT, "predicate identifier")
    pred = Symbol(pred_tok.text)
    args = AbstractDatalogTerm[]
    if _cur(p).kind == TOK_LPAREN
        _advance!(p)
        if _cur(p).kind != TOK_RPAREN
            push!(args, _parse_term!(p))
            while _cur(p).kind == TOK_COMMA
                _advance!(p)
                push!(args, _parse_term!(p))
            end
        end
        _expect!(p, TOK_RPAREN, "')'")
    end
    return Atom(pred, args, false)
end

function _is_negation_start(p::_ParserState)::Bool
    tok = _cur(p)
    tok.kind == TOK_NAF && return true
    if tok.kind == TOK_IDENT && tok.text == "not"
        nxt = _peek(p, 1)
        return nxt.kind == TOK_IDENT || nxt.kind == TOK_LPAREN
    end
    return false
end

function _parse_negated_atom!(p::_ParserState)::Atom
    tok = _cur(p)
    if tok.kind == TOK_NAF
        _advance!(p)
        if _cur(p).kind == TOK_LPAREN
            _advance!(p)
            a = _parse_positive_atom!(p)
            _expect!(p, TOK_RPAREN, "')'")
            return Atom(a.predicate, a.args, true)
        else
            a = _parse_positive_atom!(p)
            return Atom(a.predicate, a.args, true)
        end
    elseif tok.kind == TOK_IDENT && tok.text == "not"
        _advance!(p)
        if _cur(p).kind == TOK_LPAREN
            _advance!(p)
            a = _parse_positive_atom!(p)
            _expect!(p, TOK_RPAREN, "')'")
            return Atom(a.predicate, a.args, true)
        else
            a = _parse_positive_atom!(p)
            return Atom(a.predicate, a.args, true)
        end
    end
    _parse_error(p, "Expected negation ('\\+' or 'not')", tok)
end

function _parse_head_atom!(p::_ParserState)::Atom
    if _is_negation_start(p)
        return _parse_negated_atom!(p)
    end
    return _parse_positive_atom!(p)
end

function _parse_body_item!(
        p::_ParserState, atoms::Vector{Atom}, constraints::Vector{Constraint}
    )
    if _is_negation_start(p)
        push!(atoms, _parse_negated_atom!(p))
        return nothing
    end
    # Check 1-token lookahead: if next token is a comparison operator, parse a Constraint.
    nxt = _peek(p, 1)
    if _is_comparison_tok(nxt.kind)
        lhs = _parse_term!(p)
        op_tok = _advance!(p)
        rhs = _parse_term!(p)
        push!(constraints, Constraint(_tok_to_constraint_op(op_tok.kind), lhs, rhs))
        return nothing
    end
    push!(atoms, _parse_positive_atom!(p))
    return nothing
end

function _atom_to_ground_fact(a::Atom, p::_ParserState, tok::_Token)::Fact
    a.negated && _parse_error(p, "Facts cannot be negated", tok)
    vals = Vector{DatalogValue}(undef, length(a.args))
    for i in eachindex(a.args)
        arg = a.args[i]
        if arg isa Const
            vals[i] = arg.value
        else
            _parse_error(
                p,
                "Facts must contain only constant arguments (found $(arg) in $(a))",
                tok,
            )
        end
    end
    return Fact(a.predicate, Tuple(vals))
end

"""
    parse_datalog(source::AbstractString) -> DatalogProgram

Parse Datalog source text into a [`DatalogProgram`](@ref).

# Supported Syntax
- **Facts:** `feeds_on(orca, grey_seal).`, `survey(1, "St Andrews", blue_mussel, 342).`,
  `alarm().`, `alarm.`
- **Rules (single- or multi-head):**
  `depends_on(X, Y) :- feeds_on(X, Y).`
  `h1(X), h2(X) :- base(X).`
- **Negation-as-failure:** `\\+ controlled(X)`, `\\+controlled(X)`, `not controlled(X)`,
  `not(controlled(X))`.
- **Constraints:** `X != Y`, `X \\== Y`, `X == Y`, `C > 70`, `W <= -3`, `N >= 10`, `A < B`.
- **Terms:** variables (`X`, `_tmp`, `?x`), wildcards (`_`), symbol constants
  (`grey_seal`), booleans (`true`, `false`), integers (`-3`, `42`), floats (`3.14`,
  `1.5e-2`), single- or double-quoted strings (`"St Andrews"`, `'site A'`).
- **Comments:** `% ...` and `# ...` to end of line.

Throws [`DatalogParseError`](@ref) with line number and statement snippet on malformed input.
"""
function parse_datalog(source::AbstractString)::DatalogProgram
    src = String(source)
    lines = split(src, '\n')
    tokens = _tokenize(src, lines)
    p = _ParserState(tokens, 1, lines)
    prog = DatalogProgram()

    while _cur(p).kind != TOK_EOF
        stmt_tok = _cur(p)
        heads = Atom[_parse_head_atom!(p)]
        while _cur(p).kind == TOK_COMMA
            _advance!(p)
            push!(heads, _parse_head_atom!(p))
        end

        sep = _cur(p)
        if sep.kind == TOK_DOT
            _advance!(p)
            length(heads) == 1 || _parse_error(
                p,
                "Multiple atoms before '.' without ':-' (terminate each fact with '.')",
                stmt_tok,
            )
            add_fact!(prog, _atom_to_ground_fact(heads[1], p, stmt_tok))
        elseif sep.kind == TOK_NECK
            _advance!(p)
            if _cur(p).kind == TOK_DOT
                _parse_error(p, "Rule body cannot be empty after ':-'", _cur(p))
            end
            body_atoms = Atom[]
            constraints = Constraint[]
            _parse_body_item!(p, body_atoms, constraints)
            while _cur(p).kind == TOK_COMMA
                _advance!(p)
                _parse_body_item!(p, body_atoms, constraints)
            end
            _expect!(p, TOK_DOT, "'.' at end of rule")
            add_rule!(prog, heads, body_atoms, constraints)
        else
            _parse_error(
                p,
                "Expected '.' or ':-' after head atom, got '$(isempty(sep.text) ? "end of input" : sep.text)'",
                sep,
            )
        end
    end

    return prog
end

"""
    parse_query(source::AbstractString) -> Tuple{Vector{Atom}, Vector{Constraint}}

Parse a Datalog conjunctive query string (with optional leading `?-` and optional
trailing `.`) into `(atoms, constraints)`. Wildcards (`_`) are preserved as
[`Wildcard`](@ref) so [`query`](@ref) omits them from returned binding dictionaries.

Throws [`DatalogParseError`](@ref) on malformed query input.
"""
function parse_query(source::AbstractString)::Tuple{Vector{Atom}, Vector{Constraint}}
    src = String(source)
    lines = split(src, '\n')
    tokens = _tokenize(src, lines)
    p = _ParserState(tokens, 1, lines)

    if _cur(p).kind == TOK_QUERY
        _advance!(p)
    end
    _cur(p).kind == TOK_EOF && _parse_error(p, "Query cannot be empty", _cur(p))

    atoms = Atom[]
    constraints = Constraint[]
    _parse_body_item!(p, atoms, constraints)
    while _cur(p).kind == TOK_COMMA
        _advance!(p)
        _parse_body_item!(p, atoms, constraints)
    end

    if _cur(p).kind == TOK_DOT
        _advance!(p)
    end
    _expect!(p, TOK_EOF, "end of query")
    return atoms, constraints
end
