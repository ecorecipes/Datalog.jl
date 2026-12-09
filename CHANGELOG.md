# Changelog

All notable changes to `Datalog.jl` are documented in this file.

## [0.1.0] - 2026-12-09

### Added
- **Core $k$-ary Datalog IR (`src/types.jl`):** `Const`, `Var`, `Wildcard`, `Atom`, `Constraint`,
  `Rule`, `Fact`, `DatalogProgram`, `DerivationStep`, `DerivationNode`, `DatalogResult`, and
  typed error hierarchy (`DatalogError`, `DatalogParseError`, `DatalogSafetyError`,
  `UnstratifiableProgramError`, `DatalogIterationLimitError`).
- **Text parser (`src/parser.jl`):** `parse_datalog` and `parse_query` supporting arbitrary
  arity facts and rules (including multi-head rules), negation-as-failure (`\+`, `not`, `not(...)`),
  comparison constraints (`!=`, `\==`, `==`, `<`, `<=`, `>`, `>=`), wildcards `_`, `%`/`#` comments,
  single/double-quoted strings, booleans, integers, and floats.
- **Range-restriction safety and Tarjan SCC stratification (`src/stratification.jl`):**
  `check_safety`, `stratify`, and `strata` enforcing range-restriction on heads, negated atoms,
  and constraints, and assigning minimal strata `0, 1, 2, ...` with explicit negative-cycle
  witness reporting.
- **Indexed semi-naive evaluator and provenance (`src/engine.jl`):** Term interning,
  lazy incremental per-column hash indices, greedy join ordering with eager constraint and
  negation pushdown, synchronous semi-naive delta expansion, `max_iterations` enforcement,
  and minimal-depth derivation provenance (`track_provenance = true`, `explain`,
  `derivation_tree`, `edb_leaves`, `proof_depth`).
- **Ergonomic query API (`src/query.jl`):** `evaluate`, `facts`, `has_fact`, `derived_facts`,
  `edb_facts`, and conjunctive `query` over patterns, atom vectors, or query strings.
