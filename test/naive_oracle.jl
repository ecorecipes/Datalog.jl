# Independent naive bottom-up stratified fixpoint oracle for cross-checking semi-naive evaluation.
# Intentionally shares ZERO implementation with `src/engine.jl` or `src/stratification.jl`:
# - Computes strata by naive Bellman-Ford relaxation over predicate keys.
# - Evaluates every rule in each stratum by brute-force backtracking over full fact sets
#   until no new fact is produced across a complete pass over all rules in the stratum.

function _oracle_val_eq(a::DatalogValue, b::DatalogValue)::Bool
    return typeof(a) === typeof(b) && isequal(a, b)
end

function _oracle_eval_constraint(c::Constraint, env::Dict{Symbol, DatalogValue})::Bool
    lhs = c.lhs isa Var ? env[c.lhs.name] : (c.lhs::Const).value
    rhs = c.rhs isa Var ? env[c.rhs.name] : (c.rhs::Const).value
    op = c.op
    if op === :!=
        return !_oracle_val_eq(lhs, rhs)
    elseif op === :(==)
        return _oracle_val_eq(lhs, rhs)
    elseif (lhs isa Int || lhs isa Float64) && (rhs isa Int || rhs isa Float64)
        return op === :< ? (lhs < rhs) :
            op === :<= ? (lhs <= rhs) :
            op === :> ? (lhs > rhs) :
            (lhs >= rhs)
    elseif lhs isa String && rhs isa String
        return op === :< ? (lhs < rhs) :
            op === :<= ? (lhs <= rhs) :
            op === :> ? (lhs > rhs) :
            (lhs >= rhs)
    elseif lhs isa Symbol && rhs isa Symbol
        return op === :< ? isless(lhs, rhs) :
            op === :<= ? (isless(lhs, rhs) || lhs === rhs) :
            op === :> ? isless(rhs, lhs) :
            (isless(rhs, lhs) || lhs === rhs)
    elseif lhs isa Bool && rhs isa Bool
        return op === :< ? (lhs < rhs) :
            op === :<= ? (lhs <= rhs) :
            op === :> ? (lhs > rhs) :
            (lhs >= rhs)
    end
    return false
end

function _oracle_stratify(prog::DatalogProgram)::Dict{Tuple{Symbol, Int}, Int}
    preds = Set{Tuple{Symbol, Int}}()
    for k in keys(prog.facts)
        push!(preds, k)
    end
    for r in prog.rules
        push!(preds, (r.head.predicate, arity(r.head)))
        for b in r.body
            push!(preds, (b.predicate, arity(b)))
        end
    end
    st = Dict{Tuple{Symbol, Int}, Int}(p => 0 for p in preds)
    limit = length(preds) + 1
    changed = true
    while changed
        changed = false
        for r in prog.rules
            hk = (r.head.predicate, arity(r.head))
            for b in r.body
                bk = (b.predicate, arity(b))
                req = b.negated ? (st[bk] + 1) : st[bk]
                if req > st[hk]
                    req > limit && error("Oracle detected unstratifiable program")
                    st[hk] = req
                    changed = true
                end
            end
        end
    end
    return st
end

function _oracle_match_pos!(
        pos_atoms::Vector{Atom},
        idx::Int,
        env::Dict{Symbol, DatalogValue},
        db::Dict{Tuple{Symbol, Int}, Set{Fact}},
        out_envs::Vector{Dict{Symbol, DatalogValue}},
    )
    if idx > length(pos_atoms)
        push!(out_envs, copy(env))
        return nothing
    end
    a = pos_atoms[idx]
    fset = get(db, (a.predicate, arity(a)), nothing)
    fset === nothing && return nothing
    for f in fset
        bound_here = Symbol[]
        ok = true
        for i in 1:arity(a)
            term = a.args[i]
            val = f.args[i]
            if term isa Const
                if !_oracle_val_eq(term.value, val)
                    ok = false
                    break
                end
            elseif term isa Var
                if haskey(env, term.name)
                    if !_oracle_val_eq(env[term.name], val)
                        ok = false
                        break
                    end
                else
                    env[term.name] = val
                    push!(bound_here, term.name)
                end
            end
        end
        if ok
            _oracle_match_pos!(pos_atoms, idx + 1, env, db, out_envs)
        end
        for v in bound_here
            delete!(env, v)
        end
    end
    return nothing
end

function _naive_oracle(prog::DatalogProgram)::Set{Fact}
    st = _oracle_stratify(prog)
    db = Dict{Tuple{Symbol, Int}, Set{Fact}}()
    all_facts = Set{Fact}()
    for (k, flist) in prog.facts
        fset = get!(Set{Fact}, db, k)
        for f in flist
            push!(fset, f)
            push!(all_facts, f)
        end
    end

    isempty(st) && return all_facts
    max_s = maximum(values(st))

    for s in 0:max_s
        s_rules = [r for r in prog.rules if st[(r.head.predicate, arity(r.head))] == s]
        isempty(s_rules) && continue
        changed = true
        while changed
            changed = false
            new_facts = Fact[]
            for r in s_rules
                pos_atoms = [b for b in r.body if !b.negated]
                neg_atoms = [b for b in r.body if b.negated]
                envs = Dict{Symbol, DatalogValue}[]
                _oracle_match_pos!(pos_atoms, 1, Dict{Symbol, DatalogValue}(), db, envs)
                for env in envs
                    # Check constraints
                    c_ok = true
                    for c in r.constraints
                        if !_oracle_eval_constraint(c, env)
                            c_ok = false
                            break
                        end
                    end
                    c_ok || continue

                    # Check negations
                    n_ok = true
                    for na in neg_atoms
                        nvals = DatalogValue[
                            t isa Var ? env[t.name] : (t::Const).value for t in na.args
                        ]
                        nf = Fact(na.predicate, Tuple(nvals))
                        nfset = get(db, (na.predicate, arity(na)), nothing)
                        if nfset !== nothing && (nf in nfset)
                            n_ok = false
                            break
                        end
                    end
                    n_ok || continue

                    # Instantiate head
                    hvals = DatalogValue[
                        t isa Var ? env[t.name] : (t::Const).value for t in r.head.args
                    ]
                    hf = Fact(r.head.predicate, Tuple(hvals))
                    if hf ∉ all_facts
                        push!(new_facts, hf)
                    end
                end
            end
            for nf in new_facts
                if nf ∉ all_facts
                    push!(all_facts, nf)
                    push!(get!(Set{Fact}, db, (nf.predicate, arity(nf))), nf)
                    changed = true
                end
            end
        end
    end

    return all_facts
end

_naive_oracle(src::AbstractString)::Set{Fact} = _naive_oracle(parse_datalog(src))
