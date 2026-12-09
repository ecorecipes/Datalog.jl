# API Reference

```@meta
CurrentModule = Datalog
```

## Module Overview

```@docs
Datalog
```

## Exceptions

```@docs
DatalogError
DatalogParseError
DatalogSafetyError
UnstratifiableProgramError
DatalogIterationLimitError
```

## Terms and Scalar Values

```@docs
DatalogValue
AbstractDatalogTerm
Const
Var
Wildcard
```

## Intermediate Representation and Programs

```@docs
Atom
Constraint
Rule
Fact
DatalogProgram
atom
neg
fact
add_fact!
add_facts!
add_rule!
add_rules!
arity
predicates
```

## Parsing

```@docs
parse_datalog
parse_query
```

## Safety and Stratification

```@docs
Stratification
check_safety
stratify
strata
```

## Evaluation, Querying, and Provenance

```@docs
DerivationStep
DerivationNode
DatalogResult
evaluate
facts
has_fact
derived_facts
edb_facts
query
explain
derivation_tree
edb_leaves
proof_depth
```
