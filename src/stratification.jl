# Range-restriction safety verification and Tarjan SCC stratification.

"""
    check_safety(rule::Rule; rule_index::Int = 1) -> Nothing
    check_safety(prog::DatalogProgram) -> Nothing

Verify range-restriction safety for a [`Rule`](@ref) or every rule in a
[`DatalogProgram`](@ref):

1. The head atom must not be negated.
2. Every variable in the head atom must appear in at least one positive body atom.
3. Every variable in a negated body atom must appear in at least one positive body atom.
4. Every variable in a constraint must appear in at least one positive body atom.

Throws [`DatalogSafetyError`](@ref) identifying the offending rule and unsafe variable
if any condition is violated.
"""
function check_safety(rule::Rule; rule_index::Int = 1)::Nothing
    if rule.head.negated
        throw(
            DatalogSafetyError(
                "Rule $(rule_index) has a negated head atom $(rule.head)",
                rule_index,
                nothing,
            )
        )
    end

    pos_vars = Set{Symbol}()
    for b in rule.body
        b.negated && continue
        for arg in b.args
            arg isa Var && push!(pos_vars, arg.name)
        end
    end

    for arg in rule.head.args
        if arg isa Var && arg.name ∉ pos_vars
            throw(
                DatalogSafetyError(
                    "Unsafe head variable $(arg.name) in rule $(rule_index): " *
                        "does not appear in any positive body atom",
                    rule_index,
                    arg.name,
                )
            )
        elseif arg isa Wildcard
            throw(
                DatalogSafetyError(
                    "Unsafe wildcard '_' in head of rule $(rule_index)",
                    rule_index,
                    nothing,
                )
            )
        end
    end

    for b in rule.body
        b.negated || continue
        for arg in b.args
            if arg isa Var && arg.name ∉ pos_vars
                throw(
                    DatalogSafetyError(
                        "Unsafe variable $(arg.name) in negated atom $(b) of rule $(rule_index): " *
                            "does not appear in any positive body atom",
                        rule_index,
                        arg.name,
                    )
                )
            elseif arg isa Wildcard
                throw(
                    DatalogSafetyError(
                        "Unsafe wildcard '_' in negated atom $(b) of rule $(rule_index)",
                        rule_index,
                        nothing,
                    )
                )
            end
        end
    end

    for c in rule.constraints
        for term in (c.lhs, c.rhs)
            if term isa Var && term.name ∉ pos_vars
                throw(
                    DatalogSafetyError(
                        "Unsafe variable $(term.name) in constraint $(c) of rule $(rule_index): " *
                            "does not appear in any positive body atom",
                        rule_index,
                        term.name,
                    )
                )
            elseif term isa Wildcard
                throw(
                    DatalogSafetyError(
                        "Unsafe wildcard '_' in constraint $(c) of rule $(rule_index)",
                        rule_index,
                        nothing,
                    )
                )
            end
        end
    end

    return nothing
end

function check_safety(prog::DatalogProgram)::Nothing
    for (i, r) in enumerate(prog.rules)
        check_safety(r; rule_index = i)
    end
    return nothing
end

# ─── Tarjan SCC Algorithm & Stratification ────────────────────────────────────

mutable struct _TarjanState
    next_index::Int
    index::Vector{Int}
    lowlink::Vector{Int}
    on_stack::Vector{Bool}
    stack::Vector{Int}
    sccs::Vector{Vector{Int}}
end

function _tarjan_visit!(st::_TarjanState, v::Int, adj::Vector{Vector{Int}})
    st.next_index += 1
    st.index[v] = st.next_index
    st.lowlink[v] = st.next_index
    push!(st.stack, v)
    st.on_stack[v] = true

    for w in adj[v]
        if st.index[w] == 0
            _tarjan_visit!(st, w, adj)
            if st.lowlink[w] < st.lowlink[v]
                st.lowlink[v] = st.lowlink[w]
            end
        elseif st.on_stack[w]
            if st.index[w] < st.lowlink[v]
                st.lowlink[v] = st.index[w]
            end
        end
    end

    if st.lowlink[v] == st.index[v]
        comp = Int[]
        while true
            w = pop!(st.stack)
            st.on_stack[w] = false
            push!(comp, w)
            w == v && break
        end
        push!(st.sccs, comp)
    end
    return nothing
end

function _find_cycle_witness(
        start_u::Int,
        neg_target_v::Int,
        adj::Vector{Vector{Int}},
        in_comp::Set{Int},
    )::Vector{Int}
    # Edge start_u --(neg)--> neg_target_v exists; find shortest path neg_target_v ->* start_u in SCC.
    if start_u == neg_target_v
        return Int[start_u, start_u]
    end
    parent = Dict{Int, Int}(neg_target_v => 0)
    queue = Int[neg_target_v]
    head = 1
    found = false
    while head <= length(queue)
        cur = queue[head]
        head += 1
        if cur == start_u
            found = true
            break
        end
        for nxt in adj[cur]
            nxt in in_comp || continue
            haskey(parent, nxt) && continue
            parent[nxt] = cur
            push!(queue, nxt)
        end
    end
    if !found
        return Int[start_u, neg_target_v, start_u]
    end
    # Reconstruct neg_target_v -> ... -> start_u
    path = Int[]
    cur = start_u
    while cur != 0
        push!(path, cur)
        cur = parent[cur]
    end
    reverse!(path)
    # Prepend start_u so cycle is start_u -> neg_target_v -> ... -> start_u
    cycle = Int[start_u]
    append!(cycle, path)
    return cycle
end

function _format_pred_key(k::Tuple{Symbol, Int})::String
    return string(k[1], "/", k[2])
end

"""
    stratify(prog::DatalogProgram) -> Stratification

Compute a minimal stratification of `prog` over `(predicate, arity)` nodes using
Tarjan's strongly connected components algorithm.

Every positive dependency `h -> b` satisfies `stratum(h) >= stratum(b)`, and every
negative dependency `h -> b` satisfies `stratum(h) > stratum(b)`. Minimal stratum
indices start at `0`.

Throws [`UnstratifiableProgramError`](@ref) naming the offending cycle if any
negative dependency edge lies inside a strongly connected component.
"""
function stratify(prog::DatalogProgram)::Stratification
    nodes = predicates(prog)
    n = length(nodes)
    if n == 0
        return Stratification(Dict{Tuple{Symbol, Int}, Int}(), Vector{Int}[], 0)
    end

    node_id = Dict{Tuple{Symbol, Int}, Int}()
    for (i, k) in enumerate(nodes)
        node_id[k] = i
    end

    pos_sets = [Set{Int}() for _ in 1:n]
    neg_sets = [Set{Int}() for _ in 1:n]
    all_sets = [Set{Int}() for _ in 1:n]

    for r in prog.rules
        u = node_id[(r.head.predicate, arity(r.head))]
        for b in r.body
            v = node_id[(b.predicate, arity(b))]
            push!(all_sets[u], v)
            if b.negated
                push!(neg_sets[u], v)
            else
                push!(pos_sets[u], v)
            end
        end
    end

    pos_adj = [sort!(collect(s)) for s in pos_sets]
    neg_adj = [sort!(collect(s)) for s in neg_sets]
    all_adj = [sort!(collect(s)) for s in all_sets]

    st = _TarjanState(0, zeros(Int, n), zeros(Int, n), falses(n), Int[], Vector{Int}[])
    for v in 1:n
        if st.index[v] == 0
            _tarjan_visit!(st, v, all_adj)
        end
    end

    comp_of = zeros(Int, n)
    for (ci, comp) in enumerate(st.sccs)
        for v in comp
            comp_of[v] = ci
        end
    end

    # Check for any negative edge inside an SCC.
    for comp in st.sccs
        in_comp = Set{Int}(comp)
        sorted_comp = sort(comp)
        for u in sorted_comp
            for v in neg_adj[u]
                if v in in_comp
                    witness_ids = _find_cycle_witness(u, v, all_adj, in_comp)
                    cycle = Tuple{Symbol, Int}[nodes[id] for id in witness_ids]
                    cycle_str = join((_format_pred_key(k) for k in cycle), " -> ")
                    throw(
                        UnstratifiableProgramError(
                            "Program is not stratifiable: negative recursion cycle $(cycle_str)",
                            cycle,
                        )
                    )
                end
            end
        end
    end

    # Tarjan emits SCCs in reverse topological order of dependency edges (u -> dep),
    # so every cross-SCC dependency of `comp` already has its final stratum assigned.
    pred_stratum = zeros(Int, n)
    for (ci, comp) in enumerate(st.sccs)
        s = 0
        for u in comp
            for v in pos_adj[u]
                if comp_of[v] != ci
                    req = pred_stratum[v]
                    req > s && (s = req)
                end
            end
            for v in neg_adj[u]
                req = pred_stratum[v] + 1
                req > s && (s = req)
            end
        end
        for u in comp
            pred_stratum[u] = s
        end
    end

    predicate_strata = Dict{Tuple{Symbol, Int}, Int}()
    max_s = 0
    for i in 1:n
        s = pred_stratum[i]
        predicate_strata[nodes[i]] = s
        s > max_s && (max_s = s)
    end

    num_strata = max_s + 1
    rule_strata = [Int[] for _ in 1:num_strata]
    for (ri, r) in enumerate(prog.rules)
        hs = predicate_strata[(r.head.predicate, arity(r.head))]
        push!(rule_strata[hs + 1], ri)
    end

    return Stratification(predicate_strata, rule_strata, num_strata)
end

"""
    strata(prog::DatalogProgram) -> Dict{Tuple{Symbol, Int}, Int}
    strata(res::DatalogResult) -> Dict{Tuple{Symbol, Int}, Int}

Return the mapping from `(predicate, arity)` to its minimal stratum index (`0, 1, ...`).
"""
strata(prog::DatalogProgram)::Dict{Tuple{Symbol, Int}, Int} = stratify(prog).predicate_strata
strata(res::DatalogResult)::Dict{Tuple{Symbol, Int}, Int} = copy(res.strata)
