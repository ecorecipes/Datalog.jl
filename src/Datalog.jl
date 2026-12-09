"""
    Datalog

A pure-Julia, zero-dependency \$k\$-ary stratified semi-naive Datalog engine with
comparison constraints, conjunctive querying, and minimal-depth derivation provenance.

# Core Components

- **Terms and IR:** [`Const`](@ref), [`Var`](@ref), [`Wildcard`](@ref), [`Atom`](@ref),
  [`Constraint`](@ref), [`Rule`](@ref), [`Fact`](@ref), [`DatalogProgram`](@ref).
- **Parsing:** [`parse_datalog`](@ref), [`parse_query`](@ref).
- **Safety and Stratification:** [`check_safety`](@ref), [`stratify`](@ref),
  [`strata`](@ref).
- **Evaluation and Querying:** [`evaluate`](@ref), [`facts`](@ref), [`has_fact`](@ref),
  [`derived_facts`](@ref), [`edb_facts`](@ref), [`query`](@ref).
- **Provenance:** [`DerivationStep`](@ref), [`DerivationNode`](@ref), [`explain`](@ref),
  [`derivation_tree`](@ref), [`edb_leaves`](@ref), [`proof_depth`](@ref).
"""
module Datalog

export DatalogError,
    DatalogParseError,
    DatalogSafetyError,
    UnstratifiableProgramError,
    DatalogIterationLimitError,
    DatalogValue,
    AbstractDatalogTerm,
    Const,
    Var,
    Wildcard,
    Atom,
    Constraint,
    Rule,
    Fact,
    DatalogProgram,
    atom,
    neg,
    fact,
    add_fact!,
    add_facts!,
    add_rule!,
    add_rules!,
    arity,
    predicates,
    parse_datalog,
    parse_query,
    Stratification,
    check_safety,
    stratify,
    strata,
    DerivationStep,
    DerivationNode,
    DatalogResult,
    evaluate,
    facts,
    has_fact,
    derived_facts,
    edb_facts,
    query,
    explain,
    derivation_tree,
    edb_leaves,
    proof_depth

include("types.jl")
include("parser.jl")
include("stratification.jl")
include("engine.jl")
include("query.jl")

end # module Datalog
