# User Guide

```@meta
CurrentModule = Datalog
```

## Building Programs

You can build a [`DatalogProgram`](@ref) either from Datalog text with [`parse_datalog`](@ref)
or programmatically using [`DatalogProgram`](@ref), [`add_fact!`](@ref), and [`add_rule!`](@ref).

```@example guide
using Datalog

prog = DatalogProgram()
add_facts!(prog, [
    fact(:feeds_on, :orca, :grey_seal),
    fact(:feeds_on, :grey_seal, :cod),
    fact(:feeds_on, :cod, :sandeel),
    fact(:controlled, :cod),
])
add_rule!(prog, atom(:depends_on, Var(:X), Var(:Y)), [atom(:feeds_on, Var(:X), Var(:Y))])
add_rule!(
    prog,
    atom(:depends_on, Var(:X), Var(:Z)),
    [atom(:depends_on, Var(:X), Var(:Y)), atom(:depends_on, Var(:Y), Var(:Z))],
)
res = evaluate(prog; track_provenance = true)
facts(res, :depends_on)
```

## Value Semantics and Constraints

Constants in `Datalog.jl` hold canonical [`DatalogValue`](@ref) scalars: `Symbol`, `String`,
`Int`, `Float64`, and `Bool`.

- **Type-strict identity (`==`, `isequal`, `hash`, unification, `:==`, `:!=`)**:
  `Const(1) != Const(1.0)` and `Const(true) != Const(1)`. Floating-point `-0.0` is
  canonicalized to `0.0`. This prevents accidental hash or set collisions between
  booleans, integers, and floating-point numbers.
- **Numeric and canonical ordering (`:<`, `:<=`, `:>`, `:>=`)**:
  `Int` and `Float64` values compare seamlessly as real numbers (so `82.5 > 70` and
  `71 > 70` both succeed). Same-typed `String`, `Symbol`, and `Bool` values compare
  lexicographically/canonically. Comparing incompatible types (e.g., `"site" > 0` or
  `true > 0`) evaluates to `false`.

## Safety and Stratified Negation

Before evaluation, [`check_safety`](@ref) verifies range-restriction safety:

1. No rule head may be negated.
2. Every variable occurring in a rule head, negated body atom, or constraint must occur in
   at least one positive body atom of the same rule.

Wildcards (`_`) inside a [`Rule`](@ref) are replaced with fresh unique anonymous variables,
so `prey(P) :- feeds_on(_, P).` projects cleanly while negated existential patterns should
use an auxiliary positive projection predicate:

```@example guide
ash_src = """
associated(ash_moth, fraxinus_excelsior, obligate).
conservation_status(ash_moth, endangered).
site_survey(1, "Wytham Woods", fraxinus_excelsior, 82.5).
site_survey(2, "Epping Forest", fraxinus_excelsior, 70.0).
present_at(ash_moth, "Wytham Woods").

threatened(endangered).
critical_extinction(Sp) :-
    associated(Sp, fraxinus_excelsior, obligate),
    conservation_status(Sp, St),
    threatened(St).
severe_site(Site, Pct) :-
    site_survey(_, Site, fraxinus_excelsior, Pct),
    Pct > 70.
is_severe(Site) :- severe_site(Site, _).
watch_site(Site) :-
    site_survey(_, Site, fraxinus_excelsior, _),
    \\+ is_severe(Site).
"""

ash_res = evaluate(ash_src)
strata(ash_res)
```

[`stratify`](@ref) builds the dependency graph over `(predicate, arity)` nodes, finds
strongly connected components via Tarjan's algorithm, and throws
[`UnstratifiableProgramError`](@ref) with an explicit cycle witness if any negative edge
lies inside an SCC.

## Conjunctive Queries and Provenance

Use [`query`](@ref) with an [`Atom`](@ref), a vector of atoms plus constraints, or a
Datalog query string to retrieve deduplicated, canonically sorted variable bindings:

```@example guide
query(res, "depends_on(orca, X), \\+ controlled(X)")
```

When `evaluate(...; track_provenance = true)` is used, [`explain`](@ref) (or
[`derivation_tree`](@ref)) constructs the minimal-depth recursive [`DerivationNode`](@ref)
proof trace back to base EDB facts:

```@example guide
tree = explain(res, :depends_on, :orca, :sandeel)
(depth = proof_depth(tree), leaves = edb_leaves(tree))
```
