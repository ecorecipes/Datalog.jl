# Ergonomic query, fact inspection, and conjunctive query evaluation API.

# ─── Fact Inspection Helpers ──────────────────────────────────────────────────

"""
    facts(result::DatalogResult) -> Vector{Fact}
    facts(result::DatalogResult, predicate::Symbol; arity::Union{Int, Nothing} = nothing) -> Vector{Tuple{Vararg{DatalogValue}}}

Retrieve canonically sorted facts from `result`.

- With no predicate argument, returns all [`Fact`](@ref)s across all predicates.
- With `predicate::Symbol`, returns a sorted vector of argument tuples for that
  predicate. Pass `arity = k` to restrict to `predicate/k` when the same predicate
  name appears with multiple arities.
"""
function facts(result::DatalogResult)::Vector{Fact}
    all_f = Fact[]
    for flist in values(result.relations)
        append!(all_f, flist)
    end
    sort!(all_f; lt = _fact_isless)
    return all_f
end

function facts(
        result::DatalogResult,
        predicate::Symbol;
        arity::Union{Int, Nothing} = nothing,
    )::Vector{Tuple{Vararg{DatalogValue}}}
    out = Tuple{Vararg{DatalogValue}}[]
    if arity !== nothing
        flist = get(result.relations, (predicate, arity), nothing)
        flist === nothing && return out
        sizehint!(out, length(flist))
        for f in flist
            push!(out, f.args)
        end
        return out
    end

    matching_arities = Int[]
    for (p, a) in keys(result.relations)
        p === predicate && push!(matching_arities, a)
    end
    sort!(matching_arities)
    for a in matching_arities
        for f in result.relations[(predicate, a)]
            push!(out, f.args)
        end
    end
    return out
end

"""
    has_fact(result::DatalogResult, f::Fact) -> Bool
    has_fact(result::DatalogResult, predicate::Symbol, args...) -> Bool

Return `true` if `f` (or `fact(predicate, args...)`) holds in `result`, in \$O(1)\$ time.
"""
function has_fact(result::DatalogResult, f::Fact)::Bool
    fset = get(result.fact_sets, (f.predicate, arity(f)), nothing)
    return fset !== nothing && (f in fset)
end

function has_fact(result::DatalogResult, predicate::Symbol, args...)::Bool
    return has_fact(result, fact(predicate, args...))
end

"""
    derived_facts(result::DatalogResult) -> Vector{Fact}
    derived_facts(result::DatalogResult, predicate::Symbol; arity::Union{Int, Nothing} = nothing) -> Vector{Tuple{Vararg{DatalogValue}}}

Return all intensionally derived facts (all facts in `result` excluding the original
base EDB facts), sorted canonically.
"""
function derived_facts(result::DatalogResult)::Vector{Fact}
    out = Fact[]
    for flist in values(result.relations)
        for f in flist
            f in result.edb_facts || push!(out, f)
        end
    end
    sort!(out; lt = _fact_isless)
    return out
end

function derived_facts(
        result::DatalogResult,
        predicate::Symbol;
        arity::Union{Int, Nothing} = nothing,
    )::Vector{Tuple{Vararg{DatalogValue}}}
    out = Tuple{Vararg{DatalogValue}}[]
    if arity !== nothing
        flist = get(result.relations, (predicate, arity), nothing)
        flist === nothing && return out
        for f in flist
            f in result.edb_facts || push!(out, f.args)
        end
        return out
    end

    matching_arities = Int[]
    for (p, a) in keys(result.relations)
        p === predicate && push!(matching_arities, a)
    end
    sort!(matching_arities)
    for a in matching_arities
        for f in result.relations[(predicate, a)]
            f in result.edb_facts || push!(out, f.args)
        end
    end
    return out
end

"""
    edb_facts(result::DatalogResult) -> Vector{Fact}
    edb_facts(prog::DatalogProgram) -> Vector{Fact}

Return all base extensional database (EDB) [`Fact`](@ref)s sorted canonically.
"""
function edb_facts(result::DatalogResult)::Vector{Fact}
    return sort!(collect(result.edb_facts); lt = _fact_isless)
end

function edb_facts(prog::DatalogProgram)::Vector{Fact}
    out = Fact[]
    for flist in values(prog.facts)
        append!(out, flist)
    end
    sort!(out; lt = _fact_isless)
    return out
end

# ─── Conjunctive Query Execution ──────────────────────────────────────────────

function _check_query_safety(atoms::Vector{Atom}, constraints::Vector{Constraint})::Nothing
    pos_vars = Set{Symbol}()
    for a in atoms
        a.negated && continue
        for arg in a.args
            arg isa Var && push!(pos_vars, arg.name)
        end
    end

    for a in atoms
        a.negated || continue
        for arg in a.args
            if arg isa Var && arg.name ∉ pos_vars
                throw(
                    DatalogSafetyError(
                        "Unsafe variable $(arg.name) in negated query atom $(a): " *
                            "does not appear in any positive query atom",
                        0,
                        arg.name,
                    )
                )
            elseif arg isa Wildcard
                throw(
                    DatalogSafetyError(
                        "Unsafe wildcard '_' in negated query atom $(a)",
                        0,
                        nothing,
                    )
                )
            end
        end
    end

    for c in constraints
        for term in (c.lhs, c.rhs)
            if term isa Var && term.name ∉ pos_vars
                throw(
                    DatalogSafetyError(
                        "Unsafe variable $(term.name) in query constraint $(c): " *
                            "does not appear in any positive query atom",
                        0,
                        term.name,
                    )
                )
            elseif term isa Wildcard
                throw(
                    DatalogSafetyError(
                        "Unsafe wildcard '_' in query constraint $(c)",
                        0,
                        nothing,
                    )
                )
            end
        end
    end

    return nothing
end

function _exec_query_step!(
        step_idx::Int,
        plan::_JoinPlan,
        full_rels::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        id_to_val::Vector{DatalogValue},
        output_slots::Vector{Int},
        seen_out::Set{Vector{Int}},
        out_tuples::Vector{Vector{Int}},
    )
    if step_idx > length(plan.steps)
        row = Vector{Int}(undef, length(output_slots))
        for i in eachindex(output_slots)
            row[i] = plan.bindings[output_slots[i]]
        end
        if row ∉ seen_out
            push!(seen_out, row)
            push!(out_tuples, row)
        end
        return nothing
    end

    step = plan.steps[step_idx]
    rel = get(full_rels, step.pred_key, nothing)
    (rel === nothing || isempty(rel.tuples)) && return nothing

    bindings = plan.bindings

    if step.all_bound
        pbuf = step.probe_buf
        for col in 1:step.arity
            pbuf[col] = step.arg_is_var[col] ? bindings[step.arg_id[col]] : step.arg_id[col]
        end
        pbuf in rel.seen || return nothing
        _check_constraints(step.checks_constraints, bindings, id_to_val) || return nothing
        _check_negations(step.checks_negations, bindings, full_rels) || return nothing
        _exec_query_step!(
            step_idx + 1, plan, full_rels, id_to_val, output_slots, seen_out, out_tuples
        )
        return nothing
    elseif !isempty(step.bound_cols)
        bucket = _select_smallest_bucket(step, rel, bindings)
        bucket === nothing && return nothing
        for row_i in bucket
            t = rel.tuples[row_i]
            if _match_tuple!(step, t, bindings) &&
                    _check_constraints(step.checks_constraints, bindings, id_to_val) &&
                    _check_negations(step.checks_negations, bindings, full_rels)
                _exec_query_step!(
                    step_idx + 1,
                    plan,
                    full_rels,
                    id_to_val,
                    output_slots,
                    seen_out,
                    out_tuples,
                )
            end
            _undo_step!(step, bindings)
        end
        return nothing
    else
        for t in rel.tuples
            if _match_tuple!(step, t, bindings) &&
                    _check_constraints(step.checks_constraints, bindings, id_to_val) &&
                    _check_negations(step.checks_negations, bindings, full_rels)
                _exec_query_step!(
                    step_idx + 1,
                    plan,
                    full_rels,
                    id_to_val,
                    output_slots,
                    seen_out,
                    out_tuples,
                )
            end
            _undo_step!(step, bindings)
        end
        return nothing
    end
end

function _binding_dict_isless(
        a::Dict{Symbol, DatalogValue},
        b::Dict{Symbol, DatalogValue},
        vars::Vector{Symbol},
    )::Bool
    for v in vars
        va = a[v]
        vb = b[v]
        if !_val_equal(va, vb)
            return _val_isless(va, vb)
        end
    end
    return false
end

"""
    query(result::DatalogResult, pattern::Atom) -> Vector{Dict{Symbol, DatalogValue}}
    query(result::DatalogResult, atoms::AbstractVector{Atom}; constraints::AbstractVector{Constraint} = Constraint[]) -> Vector{Dict{Symbol, DatalogValue}}
    query(result::DatalogResult, query_str::AbstractString) -> Vector{Dict{Symbol, DatalogValue}}

Execute a conjunctive query (optionally including negated atoms and comparison
constraints) against `result`.

Returns a canonically sorted, deduplicated vector of variable-binding dictionaries
mapping each named [`Var`](@ref) appearing in the query to its bound
[`DatalogValue`](@ref). Wildcards (`_`) match any value and are excluded from the
returned dictionaries. A satisfied ground query with no named variables returns
`[Dict{Symbol, DatalogValue}()]`; an unsatisfied query returns an empty vector.

Throws [`DatalogSafetyError`](@ref) if a variable in a negated atom or constraint is
not bound by a positive atom in the query.
"""
function query(
        result::DatalogResult,
        atoms::AbstractVector{Atom};
        constraints::AbstractVector{Constraint} = Constraint[],
    )::Vector{Dict{Symbol, DatalogValue}}
    atom_vec = collect(Atom, atoms)
    constr_vec = collect(Constraint, constraints)
    _check_query_safety(atom_vec, constr_vec)

    # Collect referenced predicates and named output variables.
    needed_preds = Set{Tuple{Symbol, Int}}()
    out_var_set = Set{Symbol}()
    for a in atom_vec
        push!(needed_preds, (a.predicate, arity(a)))
        if !a.negated
            for arg in a.args
                arg isa Var && push!(out_var_set, arg.name)
            end
        end
    end
    output_vars = sort!(collect(out_var_set))

    # Intern only the relations referenced by this query.
    tt = _TermTable()
    rels = Dict{Tuple{Symbol, Int}, _IndexedRelation}()
    for key in needed_preds
        flist = get(result.relations, key, nothing)
        flist === nothing && continue
        rel = _IndexedRelation(key[2])
        for f in flist
            t = Vector{Int}(undef, key[2])
            for i in 1:key[2]
                t[i] = _intern!(tt, f.args[i])
            end
            _rel_add!(rel, t)
        end
        rels[key] = rel
    end

    var_map = Dict{Symbol, Int}()
    pos_atoms = _CompiledPosAtom[]
    neg_atoms = _CompiledNegAtom[]
    for a in atom_vec
        is_var, ids, vslots = _compile_term_vec(a.args, var_map, tt)
        key = (a.predicate, arity(a))
        if a.negated
            push!(neg_atoms, _CompiledNegAtom(key, is_var, ids, zeros(Int, length(ids)), vslots))
        else
            push!(
                pos_atoms,
                _CompiledPosAtom(length(pos_atoms) + 1, key, arity(a), is_var, ids, vslots),
            )
        end
    end

    compiled_constraints = _CompiledConstraint[]
    for c in constr_vec
        lhs_is_var = c.lhs isa Var
        lhs_id = lhs_is_var ? _assign_var_slot!(var_map, (c.lhs::Var).name) :
            _intern!(tt, (c.lhs::Const).value)
        rhs_is_var = c.rhs isa Var
        rhs_id = rhs_is_var ? _assign_var_slot!(var_map, (c.rhs::Var).name) :
            _intern!(tt, (c.rhs::Const).value)
        req = Int[]
        lhs_is_var && push!(req, lhs_id)
        if rhs_is_var && (!lhs_is_var || rhs_id != lhs_id)
            push!(req, rhs_id)
        end
        push!(
            compiled_constraints,
            _CompiledConstraint(c.op, lhs_is_var, lhs_id, rhs_is_var, rhs_id, req),
        )
    end

    n_vars = length(var_map)
    plan = _build_join_plan(
        0,
        n_vars,
        (:_query, 0),
        Bool[],
        Int[],
        pos_atoms,
        neg_atoms,
        compiled_constraints,
        0,
    )

    output_slots = Int[var_map[v] for v in output_vars]
    seen_out = Set{Vector{Int}}()
    out_tuples = Vector{Vector{Int}}()

    fill!(plan.bindings, 0)
    if _check_constraints(plan.init_constraints, plan.bindings, tt.id_to_val) &&
            _check_negations(plan.init_negations, plan.bindings, rels)
        _exec_query_step!(
            1, plan, rels, tt.id_to_val, output_slots, seen_out, out_tuples
        )
    end

    bindings_out = Vector{Dict{Symbol, DatalogValue}}(undef, length(out_tuples))
    for (i, row) in enumerate(out_tuples)
        d = Dict{Symbol, DatalogValue}()
        for (j, vname) in enumerate(output_vars)
            d[vname] = tt.id_to_val[row[j]]
        end
        bindings_out[i] = d
    end

    if length(bindings_out) > 1 && !isempty(output_vars)
        sort!(bindings_out; lt = (a, b) -> _binding_dict_isless(a, b, output_vars))
    end
    return bindings_out
end

function query(result::DatalogResult, pattern::Atom)::Vector{Dict{Symbol, DatalogValue}}
    return query(result, Atom[pattern])
end

function query(
        result::DatalogResult, query_str::AbstractString
    )::Vector{Dict{Symbol, DatalogValue}}
    atoms, constraints = parse_query(query_str)
    return query(result, atoms; constraints = constraints)
end
