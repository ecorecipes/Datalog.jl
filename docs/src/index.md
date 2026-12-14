# Datalog.jl

Datalog is a declarative logic language for deriving new relationships from a set of
base facts using recursive `if–then` rules (for example, finding every species a predator
indirectly depends on in a food web). Unlike general-purpose logic languages such as
Prolog, Datalog evaluation always terminates on finite inputs and computes the complete
set of logical consequences without backtracking.

`Datalog.jl` is a pure-Julia, MIT-licensed, zero-dependency Julia 1.13 package providing a
general \$k\$-ary **stratified semi-naive Datalog engine** with comparison constraints,
conjunctive querying, and minimal-depth derivation provenance.

## Key Terms

- **Fact** (base / EDB — *extensional database*): a known ground tuple supplied as input,
  such as `feeds_on(cod, sandeel).`.
- **Rule** (deriving IDB — *intensional database* facts): an `if–then` clause
  `head :- body.` stating that the head holds whenever all body conditions hold (for
  example, `depends_on(X, Z) :- depends_on(X, Y), depends_on(Y, Z).`).
- **Query**: a pattern or conjunction of atoms asked against the evaluated facts to find
  all variable bindings that satisfy it, such as `depends_on(orca, X)`.
- **Negation-as-failure** (`\+ p(...)` or `not p(...)`): succeeds when `p(...)` cannot be
  derived from the program — treating what is unprovable as absent (closed-world
  assumption).
- **Stratum**: an evaluation layer ordered so that any predicate used under negation is
  computed completely in an earlier stratum before rules that negate it run; a program with
  no recursion through negation is *stratifiable*.

## Key Features

- **General \$k\$-ary relations (`arity >= 0`)**: Predicates are keyed by
  `(predicate::Symbol, arity::Int)`, supporting propositional (arity-0) facts through
  arbitrary-arity tuples and independent overloading of the same predicate name at
  different arities.
- **Typed scalar constants**: Supports `Symbol`, `String`, `Int`, `Float64`, and `Bool`
  values (`DatalogValue`) with type-strict term equality and hashing (`Const(1) != Const(1.0)`,
  `Const(true) != Const(1)`) alongside cross-type numeric ordering (`Int` vs `Float64`) in
  comparison constraints (`<`, `<=`, `>`, `>=`).
- **Clean text parser**: [`parse_datalog`](@ref) and [`parse_query`](@ref) handle standard
  Datalog rules, multi-head rules, negation-as-failure (`\+`, `not`, `not(...)`), comparison
  constraints (`!=`, `\==`, `==`, `<`, `<=`, `>`, `>=`), wildcards `_`, `%` and `#` line
  comments, single/double-quoted strings, booleans, integers, and floating-point literals.
- **Range-restriction safety and Tarjan SCC stratification**: [`check_safety`](@ref) enforces
  range-restriction on rule heads, negated atoms, and constraints; [`stratify`](@ref) computes
  minimal strata `0, 1, 2, ...` and reports explicit negative-recursion cycle witnesses via
  [`UnstratifiableProgramError`](@ref).
- **Indexed semi-naive evaluation**: [`evaluate`](@ref) interns constants to integer IDs,
  builds lazy incremental per-column hash indices, compiles greedy join plans with eager
  constraint and negation pushdown, and runs synchronous semi-naive delta expansion per
  stratum.
- **Minimal-depth provenance**: Passing `track_provenance = true` records the first
  (minimal-depth) [`DerivationStep`](@ref) for every fact so [`explain`](@ref) and
  [`derivation_tree`](@ref) trace any derived fact back to its supporting base EDB facts.

## Installation

```julia
using Pkg
Pkg.add(url = "https://github.com/ecorecipes/Datalog.jl")
```

## Quick Example

```@example quickstart
using Datalog

src = """
feeds_on(orca, grey_seal).
feeds_on(grey_seal, cod).
feeds_on(cod, sandeel).
feeds_on(puffin, sandeel).
controlled(cod).

depends_on(X, Y) :- feeds_on(X, Y).
depends_on(X, Z) :- depends_on(X, Y), depends_on(Y, Z).
shares_prey_with(X, Y) :- feeds_on(X, P), feeds_on(Y, P), X != Y.
prey(P) :- feeds_on(_, P).
uncontrolled_prey(P) :- prey(P), \\+ controlled(P).
"""

res = evaluate(src; track_provenance = true)
facts(res, :uncontrolled_prey)
```

```@example quickstart
explain(res, :depends_on, :orca, :sandeel)
```
