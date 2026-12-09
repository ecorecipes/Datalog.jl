# Datalog.jl

Pure-Julia, MIT-licensed, zero-dependency Julia 1.13 package (UUID
`38468f94-5034-4fbf-8ec1-930d18f18a73`) implementing a general $k$-ary stratified
semi-naive Datalog engine with comparison constraints, conjunctive querying, and
minimal-depth derivation provenance.

## Architecture & Invariants

- **Zero external hard dependencies:** `[deps]` is empty (pure `Base`). Only test
  extras (`Aqua`, `JET`, `Test`) and documentation (`Documenter`) appear in their
  respective environments.
- **Type-strict term equality vs numeric ordering:** `Const` holds canonical scalar
  values `DatalogValue = Union{Symbol, String, Int, Float64, Bool}` (normalizing
  `-0.0` to `0.0`). Term equality (`==`, `isequal`, `hash`, unification, `:==`, `:!=`)
  is type-strict (`Const(1) != Const(1.0)`, `Const(true) != Const(1)`), avoiding
  hash/set collisions across scalar types. Ordering constraints (`:<`, `:<=`, `:>`,
  `:>=`) compare `Int` and `Float64` seamlessly as real numbers, compare same-typed
  `String`, `Symbol`, and `Bool` values lexicographically/canonically, and evaluate
  to `false` for incompatible types.
- **Wildcard normalization:** `Wildcard()` occurrences inside `Rule` are replaced
  with unique anonymous variables (`:_w1`, `:_w2`, ...) on construction so wildcards
  in positive body atoms project cleanly while wildcards in rule heads, negated
  atoms, or constraints are rejected by `check_safety`. In `query`, wildcards match
  freely and are omitted from returned binding dictionaries.
- **Tarjan SCC stratification:** Predicate dependency graphs are keyed by
  `(predicate::Symbol, arity::Int)`. Any negative edge inside an SCC throws
  `UnstratifiableProgramError` with an explicit cycle witness. Minimal strata
  `0, 1, 2, ...` ensure `stratum(head) >= stratum(pos_body)` and
  `stratum(head) > stratum(neg_body)`.
- **Synchronous semi-naive evaluation & minimal-depth provenance:** Relations are
  interned to `Int` IDs with lazy incremental per-column hash indices and
  precompiled greedy join plans with eager constraint and negation pushdown.
  Synchronous per-iteration delta commits guarantee completeness for non-linear
  recursion and acyclic minimal-depth proof trees when `track_provenance = true`.
- **Zero `Core.Box`, zero JET reports, Aqua 11/11:** No nested closures mutating
  captured variables; all Tarjan, parser, planner, and evaluator loops pass explicit
  concrete state structs.

## Verification Commands

- Full test suite (independent naive fixpoint oracle + Aqua + JET + docstrings + zero `Core.Box`):
  `julia +1.13 --project -e 'using Pkg; Pkg.test()'`
- Formatter check:
  `julia +1.13 -e 'using Pkg; Pkg.activate(; temp=true); Pkg.add(name="Runic", version="1"); using Runic; exit(Runic.main(["--check", "--diff", "."]))'`
- Strict docs build:
  `julia +1.13 --project=docs docs/make.jl --no-deploy`
