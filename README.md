# Datalog.jl

[![CI](https://github.com/ecorecipes/Datalog.jl/actions/workflows/CI.yml/badge.svg)](https://github.com/ecorecipes/Datalog.jl/actions/workflows/CI.yml)
[![Documentation](https://github.com/ecorecipes/Datalog.jl/actions/workflows/Documentation.yml/badge.svg)](https://ecorecipes.github.io/Datalog.jl/)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Datalog is a declarative logic language for deriving new relationships from a set of
base facts using recursive `if–then` rules (for example, finding every species a predator
indirectly depends on in a food web). Unlike general-purpose logic languages such as
Prolog, Datalog evaluation always terminates on finite inputs and computes the complete
set of logical consequences without backtracking.

`Datalog.jl` is a pure-Julia, MIT-licensed, zero-dependency Julia 1.13 package providing
a general **$k$-ary stratified semi-naive Datalog engine** with comparison constraints,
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

## Overview

- **General $k$-ary IR (`src/types.jl`):** Typed constant terms (`Symbol`, `String`,
  `Int`, `Float64`, `Bool`) with type-strict term equality and canonical ordering,
  variables (`Var`), wildcards (`Wildcard`), atoms (`Atom`, `atom`, `neg`), ground
  facts (`Fact`, `fact`), comparison constraints (`Constraint`), rules (`Rule`),
  incremental program construction (`DatalogProgram`, `add_fact!`, `add_rule!`), and
  typed exceptions (`DatalogParseError`, `DatalogSafetyError`,
  `UnstratifiableProgramError`, `DatalogIterationLimitError`).
- **Text Parser (`src/parser.jl`):** `parse_datalog` and `parse_query` supporting
  arbitrary-arity facts and rules (including multi-head rules), negation-as-failure
  (`\+`, `not`, `not(...)`), constraints (`!=`, `\==`, `==`, `<`, `<=`, `>`, `>=`),
  wildcards `_`, `%` and `#` line comments, quoted strings, booleans, integers, and
  floating-point literals with line-accurate error reporting.
- **Range-Restriction Safety & Tarjan SCC Stratification (`src/stratification.jl`):**
  `check_safety` verifies every variable in rule heads, negated atoms, and constraints
  is bound by a positive body atom; `stratify` and `strata` compute minimal strata
  `0, 1, 2, ...` via Tarjan's strongly connected components algorithm and report
  explicit negative-recursion cycles on unstratifiable programs.
- **Indexed Semi-Naive Evaluation & Provenance (`src/engine.jl`):** Integer term
  interning, lazy incremental per-column hash indices, greedy join ordering with eager
  constraint and negation pushdown, synchronous semi-naive delta evaluation across
  strata, and optional minimal-depth proof traces (`track_provenance = true`,
  `explain`, `derivation_tree`, `edb_leaves`, `proof_depth`).
- **Ergonomic Query API (`src/query.jl`):** `evaluate`, `facts`, `has_fact`,
  `derived_facts`, `edb_facts`, and conjunctive `query` over patterns, atom vectors,
  or Datalog query strings.

## Quick Start

```julia
using Datalog

src = """
% Marine food web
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

has_fact(res, :depends_on, :orca, :sandeel)   # true
facts(res, :shares_prey_with)                 # [(:cod, :puffin), (:puffin, :cod)]
facts(res, :uncontrolled_prey)                # [(:grey_seal,), (:sandeel,)]

# Conjunctive query with negation
query(res, "depends_on(orca, X), \\+ controlled(X)")
# [Dict(:X => :grey_seal), Dict(:X => :sandeel)]

# Minimal-depth derivation provenance back to EDB facts
tree = explain(res, :depends_on, :orca, :sandeel)
edb_leaves(tree)
# [Fact(:feeds_on, (:cod, :sandeel)), Fact(:feeds_on, (:grey_seal, :cod)), Fact(:feeds_on, (:orca, :grey_seal))]
```
