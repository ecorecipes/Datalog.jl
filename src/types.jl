# Core IR, value semantics, terms, atoms, constraints, rules, programs, provenance, and errors.

# ─── Error Hierarchy ──────────────────────────────────────────────────────────

"""
    DatalogError <: Exception

Abstract base type for all errors raised by `Datalog.jl`.
"""
abstract type DatalogError <: Exception end

"""
    DatalogParseError(message::String, line::Int, statement::String) <: DatalogError

Error thrown when Datalog source text or a query string cannot be parsed.
Includes the 1-based `line` number and a snippet of the offending `statement`.
"""
struct DatalogParseError <: DatalogError
    message::String
    line::Int
    statement::String
end

function Base.showerror(io::IO, e::DatalogParseError)
    print(io, "DatalogParseError (line ", e.line, "): ", e.message)
    if !isempty(e.statement)
        print(io, "\n  near: ", e.statement)
    end
    return nothing
end

"""
    DatalogSafetyError(message::String, rule_index::Int, variable::Union{Symbol, Nothing}) <: DatalogError

Error thrown when a Datalog rule or query violates range-restriction safety
(for example, a negated rule head, or a variable occurring in a head, negated
body atom, or constraint that does not occur in any positive body atom).
"""
struct DatalogSafetyError <: DatalogError
    message::String
    rule_index::Int
    variable::Union{Symbol, Nothing}
end

function Base.showerror(io::IO, e::DatalogSafetyError)
    print(io, "DatalogSafetyError (rule ", e.rule_index, "): ", e.message)
    return nothing
end

"""
    UnstratifiableProgramError(message::String, cycle::Vector{Tuple{Symbol, Int}}) <: DatalogError

Error thrown when a Datalog program contains recursion through negation
(a negative dependency edge lying inside a strongly connected component of
the predicate dependency graph). `cycle` records the offending predicate/arity
cycle witness.
"""
struct UnstratifiableProgramError <: DatalogError
    message::String
    cycle::Vector{Tuple{Symbol, Int}}
end

function Base.showerror(io::IO, e::UnstratifiableProgramError)
    print(io, "UnstratifiableProgramError: ", e.message)
    return nothing
end

"""
    DatalogIterationLimitError(message::String, stratum::Int, max_iterations::Int) <: DatalogError

Error thrown when semi-naive fixpoint evaluation of `stratum` fails to converge
within `max_iterations` iterations.
"""
struct DatalogIterationLimitError <: DatalogError
    message::String
    stratum::Int
    max_iterations::Int
end

function Base.showerror(io::IO, e::DatalogIterationLimitError)
    print(io, "DatalogIterationLimitError (stratum ", e.stratum, "): ", e.message)
    return nothing
end

# ─── Scalar Values & Canonical Equality / Ordering ────────────────────────────

"""
    DatalogValue

Union of canonical scalar value types supported as Datalog constants:
`Union{Symbol, String, Int, Float64, Bool}`.

Term equality (`==`, `isequal`, `hash`, unification, `:==`, `:!=`) is **type-strict**:
`Const(1) != Const(1.0)` and `Const(true) != Const(1)`, preventing hash/set collisions
between distinct scalar types. Floating-point `-0.0` is canonicalized to `0.0`.
Ordering constraints (`:<`, `:<=`, `:>`, `:>=`) compare `Int` and `Float64` seamlessly
as real numbers.
"""
const DatalogValue = Union{Symbol, String, Int, Float64, Bool}

@inline _to_value(v::Symbol)::DatalogValue = v
@inline _to_value(v::String)::DatalogValue = v
@inline _to_value(v::AbstractString)::DatalogValue = String(v)
@inline _to_value(v::Bool)::DatalogValue = v
@inline _to_value(v::Int)::DatalogValue = v
@inline _to_value(v::Integer)::DatalogValue = Int(v)
@inline _to_value(v::Float64)::DatalogValue = iszero(v) ? 0.0 : v
@inline _to_value(v::AbstractFloat)::DatalogValue = iszero(v) ? 0.0 : Float64(v)

function _to_value(v)::DatalogValue
    throw(
        ArgumentError(
            "Unsupported Datalog constant of type $(typeof(v)). " *
                "Supported types: Symbol, AbstractString, Integer, AbstractFloat, Bool."
        )
    )
end

@inline function _val_equal(a::DatalogValue, b::DatalogValue)::Bool
    return typeof(a) === typeof(b) && isequal(a, b)
end

@inline function _val_hash(a::DatalogValue, h::UInt)::UInt
    return hash(a, hash(typeof(a), h))
end

@inline _type_rank(::Bool)::Int = 1
@inline _type_rank(::Int)::Int = 2
@inline _type_rank(::Float64)::Int = 3
@inline _type_rank(::Symbol)::Int = 4
@inline _type_rank(::String)::Int = 5

function _val_isless(a::DatalogValue, b::DatalogValue)::Bool
    ra = _type_rank(a)
    rb = _type_rank(b)
    ra != rb && return ra < rb
    if a isa Bool && b isa Bool
        return isless(a, b)
    elseif a isa Int && b isa Int
        return isless(a, b)
    elseif a isa Float64 && b isa Float64
        return isless(a, b)
    elseif a isa Symbol && b isa Symbol
        return isless(a, b)
    elseif a isa String && b isa String
        return isless(a, b)
    end
    return false
end

function _tuple_isless(a::Tuple, b::Tuple)::Bool
    la = length(a)
    lb = length(b)
    la != lb && return la < lb
    for i in 1:la
        va = a[i]
        vb = b[i]
        if !_val_equal(va, vb)
            return _val_isless(va, vb)
        end
    end
    return false
end

# Concrete wrapper for type-strict Dict/Set keys during term interning.
struct _TypedVal
    val::DatalogValue
end

Base.:(==)(a::_TypedVal, b::_TypedVal) = _val_equal(a.val, b.val)
Base.isequal(a::_TypedVal, b::_TypedVal) = _val_equal(a.val, b.val)
Base.hash(a::_TypedVal, h::UInt) = _val_hash(a.val, hash(:_TypedVal, h))

# ─── Terms ────────────────────────────────────────────────────────────────────

"""
    AbstractDatalogTerm

Abstract supertype for Datalog terms: [`Const`](@ref), [`Var`](@ref), and [`Wildcard`](@ref).
"""
abstract type AbstractDatalogTerm end

"""
    Const{T <: DatalogValue}(value::T) <: AbstractDatalogTerm

A constant Datalog term holding a canonical [`DatalogValue`](@ref) (`Symbol`, `String`,
`Int`, `Float64`, or `Bool`).

Equality (`==`, `isequal`) and hashing (`hash`) are **type-strict**: two constants are
equal if and only if they have the same concrete scalar type and `isequal` values.
In particular, `Const(1) != Const(1.0)` and `Const(true) != Const(1)`. Floating-point
`-0.0` is canonicalized to `0.0`.
"""
struct Const{T <: DatalogValue} <: AbstractDatalogTerm
    value::T
    function Const{T}(v::T) where {T <: DatalogValue}
        if v isa Float64 && iszero(v)
            return new{Float64}(0.0)
        end
        return new{T}(v)
    end
end

Const(v::Symbol) = Const{Symbol}(v)
Const(v::AbstractString) = Const{String}(String(v))
Const(v::Bool) = Const{Bool}(v)
Const(v::Integer) = Const{Int}(Int(v))
Const(v::AbstractFloat) = Const{Float64}(iszero(v) ? 0.0 : Float64(v))
Const(c::Const) = c

@inline _to_value(c::Const)::DatalogValue = c.value

Base.:(==)(a::Const, b::Const) = _val_equal(a.value, b.value)
Base.isequal(a::Const, b::Const) = _val_equal(a.value, b.value)
Base.hash(a::Const, h::UInt) = _val_hash(a.value, hash(:DatalogConst, h))

function _format_value(io::IO, v::DatalogValue)
    if v isa Symbol
        print(io, v)
    elseif v isa String
        show(io, v)
    elseif v isa Bool
        print(io, v ? "true" : "false")
    else
        print(io, v)
    end
    return nothing
end

function Base.show(io::IO, c::Const)
    _format_value(io, c.value)
    return nothing
end

"""
    Var(name::Symbol) <: AbstractDatalogTerm

A logic variable identified by `name`.
"""
struct Var <: AbstractDatalogTerm
    name::Symbol
end

Var(name::AbstractString) = Var(Symbol(name))

Base.show(io::IO, v::Var) = print(io, v.name)

"""
    Wildcard() <: AbstractDatalogTerm

An anonymous wildcard term (`_`). Each occurrence inside a [`Rule`](@ref) is replaced
with a fresh unique anonymous [`Var`](@ref) during rule construction. Inside queries
([`query`](@ref)), wildcards match any value and are omitted from returned bindings.
"""
struct Wildcard <: AbstractDatalogTerm end

Base.show(io::IO, ::Wildcard) = print(io, "_")

@inline _to_term(t::AbstractDatalogTerm)::AbstractDatalogTerm = t
@inline _to_term(v)::AbstractDatalogTerm = Const(_to_value(v))

# ─── Atoms, Facts, Constraints, Rules ─────────────────────────────────────────

"""
    Atom(predicate::Symbol, args::AbstractVector, negated::Bool = false)

A Datalog literal consisting of a `predicate` symbol, a vector of [`AbstractDatalogTerm`](@ref)
arguments (plain Julia scalar values are automatically wrapped in [`Const`](@ref)), and a
`negated` flag indicating negation-as-failure when `true`.

See also [`atom`](@ref) and [`neg`](@ref).
"""
struct Atom
    predicate::Symbol
    args::Vector{AbstractDatalogTerm}
    negated::Bool
    function Atom(predicate::Symbol, args::AbstractVector, negated::Bool = false)
        converted = AbstractDatalogTerm[_to_term(a) for a in args]
        return new(predicate, converted, negated)
    end
end

function Base.:(==)(a::Atom, b::Atom)
    a.predicate === b.predicate && a.negated == b.negated || return false
    length(a.args) == length(b.args) || return false
    for i in eachindex(a.args)
        a.args[i] == b.args[i] || return false
    end
    return true
end

Base.isequal(a::Atom, b::Atom) = a == b

function Base.hash(a::Atom, h::UInt)
    h = hash(a.negated, hash(a.predicate, hash(:DatalogAtom, h)))
    for arg in a.args
        h = hash(arg, h)
    end
    return h
end

function Base.show(io::IO, a::Atom)
    a.negated && print(io, "\\+ ")
    print(io, a.predicate, "(")
    for (i, arg) in enumerate(a.args)
        i > 1 && print(io, ", ")
        print(io, arg)
    end
    print(io, ")")
    return nothing
end

"""
    atom(predicate::Symbol, args...) -> Atom

Construct a positive [`Atom`](@ref) with `predicate` and arguments `args...`.
Plain scalar arguments are automatically wrapped in [`Const`](@ref).
"""
function atom(predicate::Symbol, args...)::Atom
    converted = AbstractDatalogTerm[_to_term(a) for a in args]
    return Atom(predicate, converted, false)
end

"""
    neg(predicate::Symbol, args...) -> Atom
    neg(a::Atom) -> Atom

Construct a negated [`Atom`](@ref) (negation-as-failure) for `predicate(args...)`,
or return the negated version of an existing [`Atom`](@ref).
"""
function neg(predicate::Symbol, args...)::Atom
    converted = AbstractDatalogTerm[_to_term(a) for a in args]
    return Atom(predicate, converted, true)
end

neg(a::Atom)::Atom = Atom(a.predicate, a.args, true)

"""
    Fact(predicate::Symbol, args::Tuple)
    Fact(predicate::Symbol, args::AbstractVector)

A ground Datalog fact storing `predicate::Symbol` and a canonical immutable tuple of
[`DatalogValue`](@ref) arguments. Equality and hashing are type-strict on arguments.

See also [`fact`](@ref).
"""
struct Fact
    predicate::Symbol
    args::Tuple{Vararg{DatalogValue}}
    function Fact(predicate::Symbol, args::Tuple)
        vals = DatalogValue[_to_value(a) for a in args]
        return new(predicate, Tuple(vals))
    end
end

Fact(predicate::Symbol, args::AbstractVector) = Fact(predicate, Tuple(args))

"""
    fact(predicate::Symbol, args...) -> Fact

Construct a ground [`Fact`](@ref) from `predicate` and scalar arguments `args...`.
"""
fact(predicate::Symbol, args...)::Fact = Fact(predicate, args)

function Base.:(==)(a::Fact, b::Fact)
    a.predicate === b.predicate || return false
    length(a.args) == length(b.args) || return false
    for i in eachindex(a.args)
        _val_equal(a.args[i], b.args[i]) || return false
    end
    return true
end

Base.isequal(a::Fact, b::Fact) = a == b

function Base.hash(f::Fact, h::UInt)
    h = hash(length(f.args), hash(f.predicate, hash(:DatalogFact, h)))
    for v in f.args
        h = _val_hash(v, h)
    end
    return h
end

function _fact_isless(a::Fact, b::Fact)::Bool
    a.predicate !== b.predicate && return isless(a.predicate, b.predicate)
    return _tuple_isless(a.args, b.args)
end

function Base.show(io::IO, f::Fact)
    print(io, f.predicate, "(")
    for (i, v) in enumerate(f.args)
        i > 1 && print(io, ", ")
        _format_value(io, v)
    end
    print(io, ")")
    return nothing
end

"""
    arity(x::Union{Atom, Fact}) -> Int

Return the number of arguments of an [`Atom`](@ref) or [`Fact`](@ref).
"""
arity(a::Atom)::Int = length(a.args)
arity(f::Fact)::Int = length(f.args)

const _VALID_CONSTRAINT_OPS = (:!=, :(==), :<, :<=, :>, :>=)

"""
    Constraint(op::Symbol, lhs, rhs)

A comparison constraint in a Datalog rule or query, evaluated once both `lhs` and `rhs`
are bound.

Supported operators:
- `:!=` (aliases `:\\==`, `:\\=`): type-strict term inequality
- `:==` (alias `:(=)`): type-strict term equality
- `:<`, `:<=`, `:>`, `:>=`: numeric ordering on `Int`/`Float64` (cross-type exact),
  lexicographical/canonical ordering on same-typed `String`, `Symbol`, or `Bool`, and
  `false` for incompatible types.
"""
struct Constraint
    op::Symbol
    lhs::AbstractDatalogTerm
    rhs::AbstractDatalogTerm
    function Constraint(op::Symbol, lhs, rhs)
        norm_op = if op === Symbol("\\==") || op === Symbol("\\=")
            :!=
        elseif op === :(=)
            :(==)
        else
            op
        end
        norm_op in _VALID_CONSTRAINT_OPS || throw(
            ArgumentError(
                "Unsupported constraint operator :$(op). " *
                    "Supported operators: :!=, :\\==, :==, :<, :<=, :>, :>="
            )
        )
        return new(norm_op, _to_term(lhs), _to_term(rhs))
    end
end

Base.:(==)(a::Constraint, b::Constraint) = a.op === b.op && a.lhs == b.lhs && a.rhs == b.rhs
Base.isequal(a::Constraint, b::Constraint) = a == b
Base.hash(c::Constraint, h::UInt) = hash(c.rhs, hash(c.lhs, hash(c.op, hash(:DatalogConstraint, h))))

function Base.show(io::IO, c::Constraint)
    print(io, c.lhs, " ", c.op, " ", c.rhs)
    return nothing
end

# Normalize Wildcard() occurrences in a rule into unique fresh Var(:_wN) terms.
function _collect_var_names!(used::Set{Symbol}, a::Atom)
    for arg in a.args
        arg isa Var && push!(used, arg.name)
    end
    return nothing
end

function _collect_var_names!(used::Set{Symbol}, c::Constraint)
    c.lhs isa Var && push!(used, c.lhs.name)
    c.rhs isa Var && push!(used, c.rhs.name)
    return nothing
end

function _fresh_wildcard_name!(used::Set{Symbol}, counter::Int)::Tuple{Symbol, Int}
    while true
        counter += 1
        cand = Symbol("_w", counter)
        if cand ∉ used
            push!(used, cand)
            return cand, counter
        end
    end
    return
end

function _replace_atom_wildcards(
        a::Atom, used::Set{Symbol}, counter::Int
    )::Tuple{Atom, Int}
    has_wc = false
    for arg in a.args
        if arg isa Wildcard
            has_wc = true
            break
        end
    end
    !has_wc && return a, counter
    new_args = Vector{AbstractDatalogTerm}(undef, length(a.args))
    for i in eachindex(a.args)
        arg = a.args[i]
        if arg isa Wildcard
            name, counter = _fresh_wildcard_name!(used, counter)
            new_args[i] = Var(name)
        else
            new_args[i] = arg
        end
    end
    return Atom(a.predicate, new_args, a.negated), counter
end

function _replace_constraint_wildcards(
        c::Constraint, used::Set{Symbol}, counter::Int
    )::Tuple{Constraint, Int}
    lhs = c.lhs
    rhs = c.rhs
    if !(lhs isa Wildcard) && !(rhs isa Wildcard)
        return c, counter
    end
    if lhs isa Wildcard
        name, counter = _fresh_wildcard_name!(used, counter)
        lhs = Var(name)
    end
    if rhs isa Wildcard
        name, counter = _fresh_wildcard_name!(used, counter)
        rhs = Var(name)
    end
    return Constraint(c.op, lhs, rhs), counter
end

function _normalize_rule_wildcards(
        head::Atom, body::Vector{Atom}, constraints::Vector{Constraint}
    )::Tuple{Atom, Vector{Atom}, Vector{Constraint}}
    used = Set{Symbol}()
    _collect_var_names!(used, head)
    for a in body
        _collect_var_names!(used, a)
    end
    for c in constraints
        _collect_var_names!(used, c)
    end
    counter = 0
    new_head, counter = _replace_atom_wildcards(head, used, counter)
    new_body = Vector{Atom}(undef, length(body))
    for i in eachindex(body)
        new_body[i], counter = _replace_atom_wildcards(body[i], used, counter)
    end
    new_constraints = Vector{Constraint}(undef, length(constraints))
    for i in eachindex(constraints)
        new_constraints[i], counter = _replace_constraint_wildcards(
            constraints[i], used, counter
        )
    end
    return new_head, new_body, new_constraints
end

"""
    Rule(head::Atom, body::AbstractVector{Atom}, constraints::AbstractVector{Constraint} = Constraint[])

A single-head Datalog rule `head :- body, constraints.`. Any [`Wildcard`](@ref)
occurrences are replaced with fresh unique anonymous [`Var`](@ref) names upon
construction. Multi-head rules can be normalized via [`add_rule!`](@ref) or
[`parse_datalog`](@ref).
"""
struct Rule
    head::Atom
    body::Vector{Atom}
    constraints::Vector{Constraint}
    function Rule(
            head::Atom,
            body::AbstractVector{Atom},
            constraints::AbstractVector{Constraint} = Constraint[],
        )
        h, b, c = _normalize_rule_wildcards(
            head, collect(Atom, body), collect(Constraint, constraints)
        )
        return new(h, b, c)
    end
end

function Base.:(==)(a::Rule, b::Rule)
    return a.head == b.head && a.body == b.body && a.constraints == b.constraints
end

Base.isequal(a::Rule, b::Rule) = a == b

function Base.hash(r::Rule, h::UInt)
    return hash(r.constraints, hash(r.body, hash(r.head, hash(:DatalogRule, h))))
end

function Base.show(io::IO, r::Rule)
    print(io, r.head)
    if !isempty(r.body) || !isempty(r.constraints)
        print(io, " :- ")
        first_item = true
        for b in r.body
            first_item || print(io, ", ")
            first_item = false
            print(io, b)
        end
        for c in r.constraints
            first_item || print(io, ", ")
            first_item = false
            print(io, c)
        end
    end
    print(io, ".")
    return nothing
end

# ─── Program ──────────────────────────────────────────────────────────────────

"""
    DatalogProgram()
    DatalogProgram(facts::AbstractVector{Fact}, rules::AbstractVector{Rule})

A Datalog program storing extensional database (EDB) [`Fact`](@ref)s grouped by
`(predicate, arity)` and intensional database (IDB) [`Rule`](@ref)s. Supports
incremental construction via [`add_fact!`](@ref), [`add_facts!`](@ref),
[`add_rule!`](@ref), and [`add_rules!`](@ref).
"""
mutable struct DatalogProgram
    facts::Dict{Tuple{Symbol, Int}, Vector{Fact}}
    fact_sets::Dict{Tuple{Symbol, Int}, Set{Fact}}
    rules::Vector{Rule}
end

function DatalogProgram()
    return DatalogProgram(
        Dict{Tuple{Symbol, Int}, Vector{Fact}}(),
        Dict{Tuple{Symbol, Int}, Set{Fact}}(),
        Rule[],
    )
end

function DatalogProgram(facts_in::AbstractVector{Fact}, rules_in::AbstractVector{Rule})
    prog = DatalogProgram()
    add_facts!(prog, facts_in)
    add_rules!(prog, rules_in)
    return prog
end

"""
    add_fact!(prog::DatalogProgram, f::Fact) -> DatalogProgram
    add_fact!(prog::DatalogProgram, predicate::Symbol, args...) -> DatalogProgram

Insert an extensional database (EDB) fact into `prog`, ignoring exact duplicates.
Returns `prog`.
"""
function add_fact!(prog::DatalogProgram, f::Fact)::DatalogProgram
    key = (f.predicate, arity(f))
    fset = get!(Set{Fact}, prog.fact_sets, key)
    if f ∉ fset
        push!(fset, f)
        push!(get!(Vector{Fact}, prog.facts, key), f)
    end
    return prog
end

function add_fact!(prog::DatalogProgram, predicate::Symbol, args...)::DatalogProgram
    return add_fact!(prog, fact(predicate, args...))
end

"""
    add_facts!(prog::DatalogProgram, fs) -> DatalogProgram

Insert every [`Fact`](@ref) in iterable `fs` into `prog`. Returns `prog`.
"""
function add_facts!(prog::DatalogProgram, fs)::DatalogProgram
    for f in fs
        add_fact!(prog, f)
    end
    return prog
end

"""
    add_rule!(prog::DatalogProgram, r::Rule) -> DatalogProgram
    add_rule!(prog::DatalogProgram, head::Atom, body::AbstractVector{Atom}, constraints::AbstractVector{Constraint} = Constraint[]) -> DatalogProgram
    add_rule!(prog::DatalogProgram, heads::AbstractVector{Atom}, body::AbstractVector{Atom}, constraints::AbstractVector{Constraint} = Constraint[]) -> DatalogProgram

Append one or more rules to `prog`. Multi-head rules (`heads::AbstractVector{Atom}`) are
normalized into one [`Rule`](@ref) per head atom. Returns `prog`.
"""
function add_rule!(prog::DatalogProgram, r::Rule)::DatalogProgram
    push!(prog.rules, r)
    return prog
end

function add_rule!(
        prog::DatalogProgram,
        head::Atom,
        body::AbstractVector{Atom},
        constraints::AbstractVector{Constraint} = Constraint[],
    )::DatalogProgram
    return add_rule!(prog, Rule(head, body, constraints))
end

function add_rule!(
        prog::DatalogProgram,
        heads::AbstractVector{Atom},
        body::AbstractVector{Atom},
        constraints::AbstractVector{Constraint} = Constraint[],
    )::DatalogProgram
    isempty(heads) && throw(ArgumentError("Rule must have at least one head atom."))
    for h in heads
        add_rule!(prog, Rule(h, body, constraints))
    end
    return prog
end

"""
    add_rules!(prog::DatalogProgram, rs) -> DatalogProgram

Append every [`Rule`](@ref) in iterable `rs` to `prog`. Returns `prog`.
"""
function add_rules!(prog::DatalogProgram, rs)::DatalogProgram
    for r in rs
        add_rule!(prog, r)
    end
    return prog
end

function Base.show(io::IO, prog::DatalogProgram)
    n_facts = sum(length, values(prog.facts); init = 0)
    print(
        io,
        "DatalogProgram(",
        n_facts,
        " facts, ",
        length(prog.rules),
        " rules)",
    )
    return nothing
end

# ─── Provenance & Evaluation Result ───────────────────────────────────────────

"""
    DerivationStep(fact::Fact, rule_index::Int, premises::Vector{Fact})

Single derivation record for `fact`. Base EDB facts have `rule_index == 0` and
empty `premises`; IDB facts derived by rule `k` record `rule_index == k` and the
positive ground premise [`Fact`](@ref)s that fired the rule.
"""
struct DerivationStep
    fact::Fact
    rule_index::Int
    premises::Vector{Fact}
end

function Base.:(==)(a::DerivationStep, b::DerivationStep)
    return a.fact == b.fact && a.rule_index == b.rule_index && a.premises == b.premises
end

Base.isequal(a::DerivationStep, b::DerivationStep) = a == b

function Base.hash(s::DerivationStep, h::UInt)
    return hash(s.premises, hash(s.rule_index, hash(s.fact, hash(:DerivationStep, h))))
end

"""
    DerivationNode(fact::Fact, rule_index::Int, premises::Vector{DerivationNode})

Recursive proof-tree node tracing a derived [`Fact`](@ref) back to its supporting
base EDB facts (`rule_index == 0`). Returned by [`explain`](@ref) and
[`derivation_tree`](@ref).
"""
struct DerivationNode
    fact::Fact
    rule_index::Int
    premises::Vector{DerivationNode}
end

function Base.:(==)(a::DerivationNode, b::DerivationNode)
    return a.fact == b.fact && a.rule_index == b.rule_index && a.premises == b.premises
end

Base.isequal(a::DerivationNode, b::DerivationNode) = a == b

function Base.hash(n::DerivationNode, h::UInt)
    return hash(n.premises, hash(n.rule_index, hash(n.fact, hash(:DerivationNode, h))))
end

function _show_derivation_node(io::IO, node::DerivationNode, indent::Int)
    for _ in 1:indent
        print(io, "  ")
    end
    print(io, node.fact)
    if node.rule_index == 0
        print(io, " [EDB]")
    else
        print(io, " [rule ", node.rule_index, "]")
    end
    for p in node.premises
        println(io)
        _show_derivation_node(io, p, indent + 1)
    end
    return nothing
end

function Base.show(io::IO, node::DerivationNode)
    _show_derivation_node(io, node, 0)
    return nothing
end

"""
    Stratification(predicate_strata, rule_strata, num_strata)

Result of stratifying a [`DatalogProgram`](@ref) via [`stratify`](@ref):
- `predicate_strata::Dict{Tuple{Symbol, Int}, Int}`: maps each `(predicate, arity)` to
  its minimal stratum index `0, 1, ..., num_strata - 1`.
- `rule_strata::Vector{Vector{Int}}`: `rule_strata[s + 1]` holds the 1-based rule indices
  belonging to stratum `s`.
- `num_strata::Int`: total number of strata (`>= 1` when any predicate is present, `0`
  for an empty program).
"""
struct Stratification
    predicate_strata::Dict{Tuple{Symbol, Int}, Int}
    rule_strata::Vector{Vector{Int}}
    num_strata::Int
end

"""
    DatalogResult

Result of evaluating a [`DatalogProgram`](@ref) with [`evaluate`](@ref).

# Fields
- `relations::Dict{Tuple{Symbol, Int}, Vector{Fact}}`: canonically sorted facts per
  `(predicate, arity)`.
- `fact_sets::Dict{Tuple{Symbol, Int}, Set{Fact}}`: hash sets for \$O(1)\$ membership.
- `edb_facts::Set{Fact}`: original extensional database facts.
- `strata::Dict{Tuple{Symbol, Int}, Int}`: stratum index per `(predicate, arity)`.
- `iterations::Dict{Int, Int}`: semi-naive iteration count executed per stratum index.
- `provenance::Dict{Fact, DerivationStep}`: first (minimal-depth) derivation step per
  fact when `track_provenance = true`, empty otherwise.
- `provenance_tracked::Bool`: whether provenance recording was enabled.
- `rules::Vector{Rule}`: copy of the evaluated rules.
"""
struct DatalogResult
    relations::Dict{Tuple{Symbol, Int}, Vector{Fact}}
    fact_sets::Dict{Tuple{Symbol, Int}, Set{Fact}}
    edb_facts::Set{Fact}
    strata::Dict{Tuple{Symbol, Int}, Int}
    iterations::Dict{Int, Int}
    provenance::Dict{Fact, DerivationStep}
    provenance_tracked::Bool
    rules::Vector{Rule}
end

function Base.show(io::IO, res::DatalogResult)
    n_total = sum(length, values(res.relations); init = 0)
    n_edb = length(res.edb_facts)
    n_derived = n_total - n_edb
    print(
        io,
        "DatalogResult(",
        n_total,
        " facts [",
        n_edb,
        " EDB, ",
        n_derived,
        " derived], ",
        length(res.relations),
        " predicates, ",
        length(res.iterations),
        " strata)",
    )
    return nothing
end

"""
    predicates(prog::DatalogProgram) -> Vector{Tuple{Symbol, Int}}
    predicates(res::DatalogResult) -> Vector{Tuple{Symbol, Int}}

Return the canonically sorted list of `(predicate, arity)` keys appearing in `prog`
or present in `res`.
"""
function predicates(prog::DatalogProgram)::Vector{Tuple{Symbol, Int}}
    keys_set = Set{Tuple{Symbol, Int}}()
    for k in keys(prog.facts)
        push!(keys_set, k)
    end
    for r in prog.rules
        push!(keys_set, (r.head.predicate, arity(r.head)))
        for b in r.body
            push!(keys_set, (b.predicate, arity(b)))
        end
    end
    return sort!(collect(keys_set))
end

function predicates(res::DatalogResult)::Vector{Tuple{Symbol, Int}}
    return sort!(collect(keys(res.relations)))
end
