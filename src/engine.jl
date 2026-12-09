# Indexed semi-naive bottom-up evaluator, constraint pushdown, and provenance tracking.

# ─── Term Interning ───────────────────────────────────────────────────────────

mutable struct _TermTable
    val_to_id::Dict{_TypedVal, Int}
    id_to_val::Vector{DatalogValue}
end

_TermTable() = _TermTable(Dict{_TypedVal, Int}(), DatalogValue[])

function _intern!(tt::_TermTable, v::DatalogValue)::Int
    key = _TypedVal(v)
    existing = get(tt.val_to_id, key, 0)
    existing != 0 && return existing
    push!(tt.id_to_val, v)
    id = length(tt.id_to_val)
    tt.val_to_id[key] = id
    return id
end

@inline function _lookup_id(tt::_TermTable, v::DatalogValue)::Int
    return get(tt.val_to_id, _TypedVal(v), 0)
end

# ─── Constraint Evaluation ────────────────────────────────────────────────────

function _eval_constraint_vals(op::Symbol, lhs::DatalogValue, rhs::DatalogValue)::Bool
    if op === :!=
        return !_val_equal(lhs, rhs)
    elseif op === :(==)
        return _val_equal(lhs, rhs)
    end

    # Ordering operators: <, <=, >, >=
    if (lhs isa Int || lhs isa Float64) && (rhs isa Int || rhs isa Float64)
        if op === :<
            return lhs < rhs
        elseif op === :<=
            return lhs <= rhs
        elseif op === :>
            return lhs > rhs
        elseif op === :>=
            return lhs >= rhs
        end
    elseif lhs isa String && rhs isa String
        if op === :<
            return lhs < rhs
        elseif op === :<=
            return lhs <= rhs
        elseif op === :>
            return lhs > rhs
        elseif op === :>=
            return lhs >= rhs
        end
    elseif lhs isa Symbol && rhs isa Symbol
        if op === :<
            return isless(lhs, rhs)
        elseif op === :<=
            return isless(lhs, rhs) || lhs === rhs
        elseif op === :>
            return isless(rhs, lhs)
        elseif op === :>=
            return isless(rhs, lhs) || lhs === rhs
        end
    elseif lhs isa Bool && rhs isa Bool
        if op === :<
            return lhs < rhs
        elseif op === :<=
            return lhs <= rhs
        elseif op === :>
            return lhs > rhs
        elseif op === :>=
            return lhs >= rhs
        end
    end
    return false
end

# ─── Indexed Relation Storage ─────────────────────────────────────────────────

mutable struct _IndexedRelation
    arity::Int
    tuples::Vector{Vector{Int}}
    seen::Set{Vector{Int}}
    col_indices::Vector{Union{Nothing, Dict{Int, Vector{Int}}}}
end

function _IndexedRelation(k::Int)
    cols = Vector{Union{Nothing, Dict{Int, Vector{Int}}}}(nothing, k)
    return _IndexedRelation(k, Vector{Int}[], Set{Vector{Int}}(), cols)
end

function _rel_add!(rel::_IndexedRelation, t::Vector{Int})::Bool
    t in rel.seen && return false
    push!(rel.seen, t)
    push!(rel.tuples, t)
    row_idx = length(rel.tuples)
    for col in 1:rel.arity
        idx = rel.col_indices[col]
        if idx !== nothing
            push!(get!(Vector{Int}, idx, t[col]), row_idx)
        end
    end
    return true
end

function _get_col_index!(rel::_IndexedRelation, col::Int)::Dict{Int, Vector{Int}}
    idx = rel.col_indices[col]
    if idx === nothing
        new_idx = Dict{Int, Vector{Int}}()
        for (ri, t) in enumerate(rel.tuples)
            push!(get!(Vector{Int}, new_idx, t[col]), ri)
        end
        rel.col_indices[col] = new_idx
        return new_idx
    end
    return idx
end

# ─── Compiled Join Plans ──────────────────────────────────────────────────────

struct _CompiledConstraint
    op::Symbol
    lhs_is_var::Bool
    lhs_id::Int
    rhs_is_var::Bool
    rhs_id::Int
    req_vars::Vector{Int}
end

struct _CompiledNegAtom
    pred_key::Tuple{Symbol, Int}
    arg_is_var::Vector{Bool}
    arg_id::Vector{Int}
    probe_buf::Vector{Int}
    req_vars::Vector{Int}
end

struct _CompiledPosAtom
    atom_idx::Int
    pred_key::Tuple{Symbol, Int}
    arity::Int
    arg_is_var::Vector{Bool}
    arg_id::Vector{Int}
    var_slots::Vector{Int}
end

struct _JoinStep
    atom_idx::Int
    use_delta::Bool
    pred_key::Tuple{Symbol, Int}
    arity::Int
    arg_is_var::Vector{Bool}
    arg_id::Vector{Int}
    bound_cols::Vector{Int}
    all_bound::Bool
    new_slots::Vector{Int}
    probe_buf::Vector{Int}
    checks_constraints::Vector{_CompiledConstraint}
    checks_negations::Vector{_CompiledNegAtom}
end

struct _JoinPlan
    rule_index::Int
    n_vars::Int
    n_pos_atoms::Int
    head_pred::Tuple{Symbol, Int}
    head_is_var::Vector{Bool}
    head_id::Vector{Int}
    pos_pred_keys::Vector{Tuple{Symbol, Int}}
    init_constraints::Vector{_CompiledConstraint}
    init_negations::Vector{_CompiledNegAtom}
    steps::Vector{_JoinStep}
    bindings::Vector{Int}
    head_buf::Vector{Int}
    premise_tuples::Vector{Vector{Int}}
end

struct _CompiledRule
    rule_index::Int
    full_plan::_JoinPlan
    delta_plans::Vector{Tuple{Tuple{Symbol, Int}, _JoinPlan}}
end

function _assign_var_slot!(var_map::Dict{Symbol, Int}, name::Symbol)::Int
    existing = get(var_map, name, 0)
    existing != 0 && return existing
    slot = length(var_map) + 1
    var_map[name] = slot
    return slot
end

function _compile_term_vec(
        args::Vector{AbstractDatalogTerm},
        var_map::Dict{Symbol, Int},
        tt::_TermTable,
    )::Tuple{Vector{Bool}, Vector{Int}, Vector{Int}}
    k = length(args)
    is_var = Vector{Bool}(undef, k)
    ids = Vector{Int}(undef, k)
    vslots = Int[]
    vset = Set{Int}()
    for i in 1:k
        arg = args[i]
        if arg isa Var
            sl = _assign_var_slot!(var_map, arg.name)
            is_var[i] = true
            ids[i] = sl
            if sl ∉ vset
                push!(vset, sl)
                push!(vslots, sl)
            end
        elseif arg isa Const
            is_var[i] = false
            ids[i] = _intern!(tt, arg.value)
        else
            # Wildcards in queries get fresh anonymous slots (never appear in rule heads)
            k_wc = length(var_map) + 1
            wc_name = Symbol("_qwc_", k_wc)
            while haskey(var_map, wc_name)
                k_wc += 1
                wc_name = Symbol("_qwc_", k_wc)
            end
            sl = _assign_var_slot!(var_map, wc_name)
            is_var[i] = true
            ids[i] = sl
            if sl ∉ vset
                push!(vset, sl)
                push!(vslots, sl)
            end
        end
    end
    return is_var, ids, vslots
end

function _all_req_bound(req::Vector{Int}, bound::Set{Int})::Bool
    for sl in req
        sl in bound || return false
    end
    return true
end

function _atom_join_score(a::_CompiledPosAtom, bound::Set{Int})::Tuple{Int, Int}
    n_bound = 0
    for i in 1:a.arity
        if !a.arg_is_var[i] || (a.arg_id[i] in bound)
            n_bound += 1
        end
    end
    all_b = n_bound == a.arity ? 1 : 0
    return (all_b, n_bound)
end

function _build_join_plan(
        rule_index::Int,
        n_vars::Int,
        head_pred::Tuple{Symbol, Int},
        head_is_var::Vector{Bool},
        head_id::Vector{Int},
        pos_atoms::Vector{_CompiledPosAtom},
        neg_atoms::Vector{_CompiledNegAtom},
        constraints::Vector{_CompiledConstraint},
        delta_pos_idx::Int, # 0 for full plan, 1..m for delta plan starting at pos_atoms[delta_pos_idx]
    )::_JoinPlan
    m = length(pos_atoms)
    bound = Set{Int}()
    used_constraints = falses(length(constraints))
    used_negations = falses(length(neg_atoms))

    # Attach 0-variable constraints and negations before step 1.
    init_constraints = _CompiledConstraint[]
    for (ci, c) in enumerate(constraints)
        if _all_req_bound(c.req_vars, bound)
            push!(init_constraints, c)
            used_constraints[ci] = true
        end
    end
    init_negations = _CompiledNegAtom[]
    for (ni, na) in enumerate(neg_atoms)
        if _all_req_bound(na.req_vars, bound)
            push!(init_negations, na)
            used_negations[ni] = true
        end
    end

    remaining = collect(1:m)
    steps = _JoinStep[]

    for step_num in 1:m
        chosen_pos = 1
        if step_num == 1 && delta_pos_idx > 0
            for (i, ri) in enumerate(remaining)
                if ri == delta_pos_idx
                    chosen_pos = i
                    break
                end
            end
        else
            best_score = (-1, -1)
            for (i, ri) in enumerate(remaining)
                sc = _atom_join_score(pos_atoms[ri], bound)
                if sc > best_score
                    best_score = sc
                    chosen_pos = i
                end
            end
        end

        ri = remaining[chosen_pos]
        deleteat!(remaining, chosen_pos)
        pa = pos_atoms[ri]

        bound_cols = Int[]
        new_slots = Int[]
        new_slot_set = Set{Int}()
        for col in 1:pa.arity
            if !pa.arg_is_var[col]
                push!(bound_cols, col)
            else
                sl = pa.arg_id[col]
                if sl in bound
                    push!(bound_cols, col)
                elseif sl ∉ new_slot_set
                    push!(new_slot_set, sl)
                    push!(new_slots, sl)
                end
            end
        end
        all_bound = length(bound_cols) == pa.arity

        for sl in new_slots
            push!(bound, sl)
        end

        step_constraints = _CompiledConstraint[]
        for (ci, c) in enumerate(constraints)
            used_constraints[ci] && continue
            if _all_req_bound(c.req_vars, bound)
                push!(step_constraints, c)
                used_constraints[ci] = true
            end
        end

        step_negations = _CompiledNegAtom[]
        for (ni, na) in enumerate(neg_atoms)
            used_negations[ni] && continue
            if _all_req_bound(na.req_vars, bound)
                push!(step_negations, na)
                used_negations[ni] = true
            end
        end

        push!(
            steps,
            _JoinStep(
                pa.atom_idx,
                step_num == 1 && delta_pos_idx > 0,
                pa.pred_key,
                pa.arity,
                pa.arg_is_var,
                pa.arg_id,
                bound_cols,
                all_bound,
                new_slots,
                zeros(Int, pa.arity),
                step_constraints,
                step_negations,
            ),
        )
    end

    pos_pred_keys = Tuple{Symbol, Int}[pa.pred_key for pa in pos_atoms]
    premise_tuples = Vector{Vector{Int}}(undef, m)
    for i in 1:m
        premise_tuples[i] = Int[]
    end

    return _JoinPlan(
        rule_index,
        n_vars,
        m,
        head_pred,
        head_is_var,
        head_id,
        pos_pred_keys,
        init_constraints,
        init_negations,
        steps,
        zeros(Int, n_vars),
        zeros(Int, length(head_id)),
        premise_tuples,
    )
end

function _compile_rule(
        rule_index::Int,
        rule::Rule,
        tt::_TermTable,
        stratum_head_preds::Set{Tuple{Symbol, Int}},
    )::_CompiledRule
    var_map = Dict{Symbol, Int}()

    pos_atoms = _CompiledPosAtom[]
    neg_atoms = _CompiledNegAtom[]
    for b in rule.body
        is_var, ids, vslots = _compile_term_vec(b.args, var_map, tt)
        key = (b.predicate, arity(b))
        if b.negated
            push!(neg_atoms, _CompiledNegAtom(key, is_var, ids, zeros(Int, length(ids)), vslots))
        else
            push!(
                pos_atoms,
                _CompiledPosAtom(length(pos_atoms) + 1, key, arity(b), is_var, ids, vslots),
            )
        end
    end

    constraints = _CompiledConstraint[]
    for c in rule.constraints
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
        push!(constraints, _CompiledConstraint(c.op, lhs_is_var, lhs_id, rhs_is_var, rhs_id, req))
    end

    head_is_var, head_id, _ = _compile_term_vec(rule.head.args, var_map, tt)
    head_pred = (rule.head.predicate, arity(rule.head))
    n_vars = length(var_map)

    full_plan = _build_join_plan(
        rule_index,
        n_vars,
        head_pred,
        head_is_var,
        head_id,
        pos_atoms,
        neg_atoms,
        constraints,
        0,
    )

    delta_plans = Tuple{Tuple{Symbol, Int}, _JoinPlan}[]
    for (idx, pa) in enumerate(pos_atoms)
        pa.pred_key in stratum_head_preds || continue
        dp = _build_join_plan(
            rule_index,
            n_vars,
            head_pred,
            head_is_var,
            head_id,
            pos_atoms,
            neg_atoms,
            constraints,
            idx,
        )
        push!(delta_plans, (pa.pred_key, dp))
    end

    return _CompiledRule(rule_index, full_plan, delta_plans)
end

# ─── Plan Execution ───────────────────────────────────────────────────────────

function _check_constraints(
        checks::Vector{_CompiledConstraint},
        bindings::Vector{Int},
        id_to_val::Vector{DatalogValue},
    )::Bool
    for c in checks
        lid = c.lhs_is_var ? bindings[c.lhs_id] : c.lhs_id
        rid = c.rhs_is_var ? bindings[c.rhs_id] : c.rhs_id
        _eval_constraint_vals(c.op, id_to_val[lid], id_to_val[rid]) || return false
    end
    return true
end

function _check_negations(
        checks::Vector{_CompiledNegAtom},
        bindings::Vector{Int},
        full_rels::Dict{Tuple{Symbol, Int}, _IndexedRelation},
    )::Bool
    for na in checks
        rel = get(full_rels, na.pred_key, nothing)
        rel === nothing && continue
        buf = na.probe_buf
        for i in eachindex(buf)
            buf[i] = na.arg_is_var[i] ? bindings[na.arg_id[i]] : na.arg_id[i]
        end
        buf in rel.seen && return false
    end
    return true
end

function _decode_tuple(t::Vector{Int}, id_to_val::Vector{DatalogValue})::Tuple{Vararg{DatalogValue}}
    vals = Vector{DatalogValue}(undef, length(t))
    for i in eachindex(t)
        vals[i] = id_to_val[t[i]]
    end
    return Tuple(vals)
end

function _emit_head!(
        plan::_JoinPlan,
        full_rels::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        next_delta::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        id_to_val::Vector{DatalogValue},
        track_provenance::Bool,
        pending_prov::Dict{Tuple{Tuple{Symbol, Int}, Vector{Int}}, DerivationStep},
    )
    hbuf = plan.head_buf
    bindings = plan.bindings
    for i in eachindex(hbuf)
        hbuf[i] = plan.head_is_var[i] ? bindings[plan.head_id[i]] : plan.head_id[i]
    end

    hkey = plan.head_pred
    full_rel = get(full_rels, hkey, nothing)
    if full_rel !== nothing && (hbuf in full_rel.seen)
        return nothing
    end

    drel = get(next_delta, hkey, nothing)
    if drel === nothing
        drel = _IndexedRelation(hkey[2])
        next_delta[hkey] = drel
    end
    hbuf in drel.seen && return nothing

    new_tuple = copy(hbuf)
    _rel_add!(drel, new_tuple)

    if track_provenance
        new_fact = Fact(hkey[1], _decode_tuple(new_tuple, id_to_val))
        premises = Vector{Fact}(undef, plan.n_pos_atoms)
        for i in 1:plan.n_pos_atoms
            pkey = plan.pos_pred_keys[i]
            premises[i] = Fact(pkey[1], _decode_tuple(plan.premise_tuples[i], id_to_val))
        end
        pending_prov[(hkey, new_tuple)] = DerivationStep(new_fact, plan.rule_index, premises)
    end
    return nothing
end

function _match_tuple!(step::_JoinStep, t::Vector{Int}, bindings::Vector{Int})::Bool
    for col in 1:step.arity
        if !step.arg_is_var[col]
            t[col] == step.arg_id[col] || return false
        else
            sl = step.arg_id[col]
            cur = bindings[sl]
            if cur == 0
                bindings[sl] = t[col]
            elseif cur != t[col]
                return false
            end
        end
    end
    return true
end

function _undo_step!(step::_JoinStep, bindings::Vector{Int})
    for sl in step.new_slots
        bindings[sl] = 0
    end
    return nothing
end

function _select_smallest_bucket(
        step::_JoinStep, rel::_IndexedRelation, bindings::Vector{Int}
    )::Union{Nothing, Vector{Int}}
    best_bucket = nothing
    best_len = typemax(Int)
    for col in step.bound_cols
        val = step.arg_is_var[col] ? bindings[step.arg_id[col]] : step.arg_id[col]
        idx = _get_col_index!(rel, col)
        bucket = get(idx, val, nothing)
        bucket === nothing && return nothing
        blen = length(bucket)
        if blen < best_len
            best_len = blen
            best_bucket = bucket
            blen <= 1 && break
        end
    end
    return best_bucket
end

function _exec_plan_step!(
        step_idx::Int,
        plan::_JoinPlan,
        full_rels::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        delta_rels::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        next_delta::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        id_to_val::Vector{DatalogValue},
        track_provenance::Bool,
        pending_prov::Dict{Tuple{Tuple{Symbol, Int}, Vector{Int}}, DerivationStep},
    )
    if step_idx > length(plan.steps)
        _emit_head!(plan, full_rels, next_delta, id_to_val, track_provenance, pending_prov)
        return nothing
    end

    step = plan.steps[step_idx]
    rel = step.use_delta ? get(delta_rels, step.pred_key, nothing) :
        get(full_rels, step.pred_key, nothing)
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
        if track_provenance
            plan.premise_tuples[step.atom_idx] = pbuf
        end
        _exec_plan_step!(
            step_idx + 1,
            plan,
            full_rels,
            delta_rels,
            next_delta,
            id_to_val,
            track_provenance,
            pending_prov,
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
                if track_provenance
                    plan.premise_tuples[step.atom_idx] = t
                end
                _exec_plan_step!(
                    step_idx + 1,
                    plan,
                    full_rels,
                    delta_rels,
                    next_delta,
                    id_to_val,
                    track_provenance,
                    pending_prov,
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
                if track_provenance
                    plan.premise_tuples[step.atom_idx] = t
                end
                _exec_plan_step!(
                    step_idx + 1,
                    plan,
                    full_rels,
                    delta_rels,
                    next_delta,
                    id_to_val,
                    track_provenance,
                    pending_prov,
                )
            end
            _undo_step!(step, bindings)
        end
        return nothing
    end
end

function _run_plan!(
        plan::_JoinPlan,
        full_rels::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        delta_rels::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        next_delta::Dict{Tuple{Symbol, Int}, _IndexedRelation},
        id_to_val::Vector{DatalogValue},
        track_provenance::Bool,
        pending_prov::Dict{Tuple{Tuple{Symbol, Int}, Vector{Int}}, DerivationStep},
    )
    fill!(plan.bindings, 0)
    _check_constraints(plan.init_constraints, plan.bindings, id_to_val) || return nothing
    _check_negations(plan.init_negations, plan.bindings, full_rels) || return nothing
    _exec_plan_step!(
        1,
        plan,
        full_rels,
        delta_rels,
        next_delta,
        id_to_val,
        track_provenance,
        pending_prov,
    )
    return nothing
end

# ─── Main Semi-Naive Stratified Evaluator ─────────────────────────────────────

"""
    evaluate(prog::DatalogProgram; max_iterations::Int = 1000, track_provenance::Bool = false) -> DatalogResult
    evaluate(source::AbstractString; max_iterations::Int = 1000, track_provenance::Bool = false) -> DatalogResult

Run stratified semi-naive bottom-up evaluation on `prog` (or Datalog text `source`).

First checks range-restriction safety ([`check_safety`](@ref)) and computes minimal
strata via Tarjan SCC stratification ([`stratify`](@ref)). Each stratum `0, 1, ...`
is evaluated synchronously to fixpoint using indexed semi-naive delta expansion.

# Keyword Arguments
- `max_iterations::Int = 1000`: maximum fixpoint iterations permitted per stratum;
  exceeding this limit throws [`DatalogIterationLimitError`](@ref).
- `track_provenance::Bool = false`: when `true`, records the first (minimal-depth)
  [`DerivationStep`](@ref) for every fact so [`explain`](@ref) and
  [`derivation_tree`](@ref) can trace derivations back to base EDB facts.
"""
function evaluate(
        prog::DatalogProgram;
        max_iterations::Int = 1000,
        track_provenance::Bool = false,
    )::DatalogResult
    max_iterations >= 1 || throw(
        ArgumentError("max_iterations must be >= 1, got $(max_iterations)")
    )

    check_safety(prog)
    strat = stratify(prog)

    tt = _TermTable()
    full_rels = Dict{Tuple{Symbol, Int}, _IndexedRelation}()
    edb_set = Set{Fact}()
    provenance = Dict{Fact, DerivationStep}()

    # Load EDB facts into indexed relations and optionally record EDB provenance.
    for (key, flist) in prog.facts
        rel = get(full_rels, key, nothing)
        if rel === nothing
            rel = _IndexedRelation(key[2])
            full_rels[key] = rel
        end
        for f in flist
            push!(edb_set, f)
            t = Vector{Int}(undef, key[2])
            for i in 1:key[2]
                t[i] = _intern!(tt, f.args[i])
            end
            _rel_add!(rel, t)
            if track_provenance
                provenance[f] = DerivationStep(f, 0, Fact[])
            end
        end
    end

    iterations = Dict{Int, Int}()
    empty_delta = Dict{Tuple{Symbol, Int}, _IndexedRelation}()

    for s in 0:(strat.num_strata - 1)
        rule_indices = strat.rule_strata[s + 1]
        if isempty(rule_indices)
            iterations[s] = 0
            continue
        end

        stratum_head_preds = Set{Tuple{Symbol, Int}}()
        stratum_body_preds = Set{Tuple{Symbol, Int}}()
        for ri in rule_indices
            r = prog.rules[ri]
            push!(stratum_head_preds, (r.head.predicate, arity(r.head)))
            for b in r.body
                b.negated && continue
                push!(stratum_body_preds, (b.predicate, arity(b)))
            end
        end

        compiled_rules = Vector{_CompiledRule}(undef, length(rule_indices))
        for (i, ri) in enumerate(rule_indices)
            compiled_rules[i] = _compile_rule(ri, prog.rules[ri], tt, stratum_head_preds)
        end

        delta_rels = empty_delta
        iter = 0

        while true
            iter += 1
            next_delta = Dict{Tuple{Symbol, Int}, _IndexedRelation}()
            pending_prov = Dict{Tuple{Tuple{Symbol, Int}, Vector{Int}}, DerivationStep}()

            if iter == 1
                for cr in compiled_rules
                    _run_plan!(
                        cr.full_plan,
                        full_rels,
                        delta_rels,
                        next_delta,
                        tt.id_to_val,
                        track_provenance,
                        pending_prov,
                    )
                end
            else
                for cr in compiled_rules
                    for (dkey, dplan) in cr.delta_plans
                        drel = get(delta_rels, dkey, nothing)
                        (drel === nothing || isempty(drel.tuples)) && continue
                        _run_plan!(
                            dplan,
                            full_rels,
                            delta_rels,
                            next_delta,
                            tt.id_to_val,
                            track_provenance,
                            pending_prov,
                        )
                    end
                end
            end

            # Check if any new facts were derived in this iteration.
            any_new = false
            any_feeds_body = false
            for (hkey, drel) in next_delta
                isempty(drel.tuples) && continue
                any_new = true
                if hkey in stratum_body_preds
                    any_feeds_body = true
                end
                frel = get(full_rels, hkey, nothing)
                if frel === nothing
                    frel = _IndexedRelation(hkey[2])
                    full_rels[hkey] = frel
                end
                for t in drel.tuples
                    _rel_add!(frel, t)
                end
            end

            if track_provenance
                for (_, step) in pending_prov
                    if !haskey(provenance, step.fact)
                        provenance[step.fact] = step
                    end
                end
            end

            if !any_new || !any_feeds_body
                iterations[s] = iter
                break
            end

            if iter >= max_iterations
                throw(
                    DatalogIterationLimitError(
                        "Stratum $(s) did not reach fixpoint within $(max_iterations) iterations",
                        s,
                        max_iterations,
                    )
                )
            end

            delta_rels = next_delta
        end
    end

    # Materialize canonically sorted relations and O(1) fact sets.
    relations = Dict{Tuple{Symbol, Int}, Vector{Fact}}()
    fact_sets = Dict{Tuple{Symbol, Int}, Set{Fact}}()
    for (key, rel) in full_rels
        isempty(rel.tuples) && continue
        flist = Vector{Fact}(undef, length(rel.tuples))
        fset = Set{Fact}()
        for (i, t) in enumerate(rel.tuples)
            f = Fact(key[1], _decode_tuple(t, tt.id_to_val))
            flist[i] = f
            push!(fset, f)
        end
        sort!(flist; lt = _fact_isless)
        relations[key] = flist
        fact_sets[key] = fset
    end

    return DatalogResult(
        relations,
        fact_sets,
        edb_set,
        strat.predicate_strata,
        iterations,
        provenance,
        track_provenance,
        copy(prog.rules),
    )
end

function evaluate(
        source::AbstractString;
        max_iterations::Int = 1000,
        track_provenance::Bool = false,
    )::DatalogResult
    return evaluate(
        parse_datalog(source);
        max_iterations = max_iterations,
        track_provenance = track_provenance,
    )
end

# ─── Provenance Inspection ────────────────────────────────────────────────────

function _build_derivation_node(
        prov::Dict{Fact, DerivationStep}, f::Fact
    )::DerivationNode
    step = prov[f]
    if step.rule_index == 0 || isempty(step.premises)
        return DerivationNode(step.fact, step.rule_index, DerivationNode[])
    end
    children = Vector{DerivationNode}(undef, length(step.premises))
    for i in eachindex(step.premises)
        children[i] = _build_derivation_node(prov, step.premises[i])
    end
    return DerivationNode(step.fact, step.rule_index, children)
end

"""
    derivation_tree(result::DatalogResult, f::Fact) -> Union{DerivationNode, Nothing}
    derivation_tree(result::DatalogResult, predicate::Symbol, args...) -> Union{DerivationNode, Nothing}

Return the minimal-depth recursive [`DerivationNode`](@ref) proof tree tracing `f`
back to base EDB facts, or `nothing` if `f` is not present in `result`.

Requires `evaluate(...; track_provenance = true)`; throws `ArgumentError` if
provenance tracking was not enabled.

See also [`explain`](@ref), [`edb_leaves`](@ref), and [`proof_depth`](@ref).
"""
function derivation_tree(result::DatalogResult, f::Fact)::Union{DerivationNode, Nothing}
    result.provenance_tracked || throw(
        ArgumentError(
            "Provenance tracking was not enabled; re-run evaluate(...; track_provenance = true)."
        )
    )
    haskey(result.provenance, f) || return nothing
    return _build_derivation_node(result.provenance, f)
end

function derivation_tree(
        result::DatalogResult, predicate::Symbol, args...
    )::Union{DerivationNode, Nothing}
    return derivation_tree(result, fact(predicate, args...))
end

"""
    explain(result::DatalogResult, f::Fact) -> Union{DerivationNode, Nothing}
    explain(result::DatalogResult, predicate::Symbol, args...) -> Union{DerivationNode, Nothing}

Alias for [`derivation_tree`](@ref): return a recursive [`DerivationNode`](@ref) proof
trace explaining how `f` was derived from base EDB facts, or `nothing` if `f` does not
hold in `result`.
"""
explain(result::DatalogResult, f::Fact)::Union{DerivationNode, Nothing} =
    derivation_tree(result, f)

function explain(
        result::DatalogResult, predicate::Symbol, args...
    )::Union{DerivationNode, Nothing}
    return derivation_tree(result, fact(predicate, args...))
end

function _collect_edb_leaves!(acc::Set{Fact}, node::DerivationNode)
    if node.rule_index == 0
        push!(acc, node.fact)
        return nothing
    end
    for child in node.premises
        _collect_edb_leaves!(acc, child)
    end
    return nothing
end

"""
    edb_leaves(node::DerivationNode) -> Vector{Fact}

Return the canonically sorted unique base EDB [`Fact`](@ref)s supporting `node`.
"""
function edb_leaves(node::DerivationNode)::Vector{Fact}
    acc = Set{Fact}()
    _collect_edb_leaves!(acc, node)
    return sort!(collect(acc); lt = _fact_isless)
end

"""
    proof_depth(node::DerivationNode) -> Int

Return the derivation depth of `node`: `0` for an EDB fact (`rule_index == 0`), `1` for
a fact derived by a body-free rule, and `1 + maximum(proof_depth, node.premises)` otherwise.
"""
function proof_depth(node::DerivationNode)::Int
    node.rule_index == 0 && return 0
    isempty(node.premises) && return 1
    max_child = 0
    for p in node.premises
        d = proof_depth(p)
        d > max_child && (max_child = d)
    end
    return 1 + max_child
end
