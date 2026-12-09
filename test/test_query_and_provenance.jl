@testset "Query API and Derivation Provenance" begin
    @testset "Conjunctive query API" begin
        src = """
        feeds_on(orca, grey_seal).
        feeds_on(grey_seal, cod).
        feeds_on(cod, sandeel).
        feeds_on(puffin, sandeel).
        controlled(cod).
        survey(1, "St Andrews", blue_mussel, 342).
        survey(2, "Aberdeen", blue_mussel, 85).
        survey(3, "Dundee", limpet, 150).

        depends_on(X, Y) :- feeds_on(X, Y).
        depends_on(X, Z) :- depends_on(X, Y), depends_on(Y, Z).
        """
        res = evaluate(src; track_provenance = true)

        # Single pattern atom query
        q1 = query(res, atom(:feeds_on, :orca, Var(:Y)))
        @test q1 == [Dict(:Y => :grey_seal)]

        # Query string with negation
        q2 = query(res, "depends_on(orca, X), \\+ controlled(X)")
        @test q2 == [Dict(:X => :grey_seal), Dict(:X => :sandeel)]

        # Conjunctive query with numeric constraint and wildcard projection + deduplication
        q3 = query(res, "survey(_, Site, blue_mussel, N), N > 100.")
        @test q3 == [Dict(:N => 342, :Site => "St Andrews")]
        @test !haskey(q3[1], :_)

        # Wildcard projection deduplicates identical bindings
        q4 = query(res, "feeds_on(_, sandeel)")
        @test q4 == [Dict{Symbol, DatalogValue}()] # satisfied ground-like query -> 1 empty dict

        q5 = query(res, "depends_on(X, _)")
        @test q5 == [Dict(:X => :cod), Dict(:X => :grey_seal), Dict(:X => :orca), Dict(:X => :puffin)]

        # Unsatisfied query returns empty vector
        @test isempty(query(res, "feeds_on(dragon, X)"))
        @test isempty(query(res, "feeds_on(sandeel, orca)"))

        # Ground negated query
        @test query(res, neg(:controlled, :orca)) == [Dict{Symbol, DatalogValue}()]
        @test isempty(query(res, neg(:controlled, :cod)))

        # Programmatic multi-atom + constraint query
        q6 = query(
            res,
            [atom(:feeds_on, Var(:A), Var(:P)), atom(:feeds_on, Var(:B), Var(:P))];
            constraints = [Constraint(:!=, Var(:A), Var(:B))],
        )
        @test q6 == [
            Dict(:A => :cod, :B => :puffin, :P => :sandeel),
            Dict(:A => :puffin, :B => :cod, :P => :sandeel),
        ]

        # Unsafe query throws DatalogSafetyError
        @test_throws DatalogSafetyError query(res, "feeds_on(X, Y), \\+ controlled(Z)")
        @test_throws DatalogSafetyError query(res, "feeds_on(X, Y), Z > 10")
        @test_throws DatalogSafetyError query(res, "feeds_on(X, Y), \\+ controlled(_)")
    end

    @testset "Derivation provenance: explain, derivation_tree, edb_leaves, proof_depth" begin
        src = """
        feeds_on(orca, grey_seal).
        feeds_on(grey_seal, cod).
        feeds_on(cod, sandeel).

        depends_on(X, Y) :- feeds_on(X, Y).
        depends_on(X, Z) :- depends_on(X, Y), depends_on(Y, Z).
        """
        res = evaluate(src; track_provenance = true)

        # Base EDB fact has rule_index == 0 and depth 0
        edb_node = explain(res, :feeds_on, :orca, :grey_seal)
        @test edb_node isa DerivationNode
        @test edb_node.rule_index == 0
        @test isempty(edb_node.premises)
        @test proof_depth(edb_node) == 0
        @test edb_leaves(edb_node) == [fact(:feeds_on, :orca, :grey_seal)]
        @test occursin("[EDB]", string(edb_node))

        # 1-hop derived fact
        hop1 = explain(res, fact(:depends_on, :orca, :grey_seal))
        @test hop1 == derivation_tree(res, :depends_on, :orca, :grey_seal)
        @test hop1.rule_index == 1
        @test proof_depth(hop1) == 1
        @test edb_leaves(hop1) == [fact(:feeds_on, :orca, :grey_seal)]

        # 3-hop chain traces back to all 3 exact EDB facts
        hop3 = explain(res, :depends_on, :orca, :sandeel)
        @test hop3 isa DerivationNode
        @test hop3.fact == fact(:depends_on, :orca, :sandeel)
        @test hop3.rule_index == 2
        @test proof_depth(hop3) == 3
        @test edb_leaves(hop3) == [
            fact(:feeds_on, :cod, :sandeel),
            fact(:feeds_on, :grey_seal, :cod),
            fact(:feeds_on, :orca, :grey_seal),
        ]
        rendered = string(hop3)
        @test occursin("depends_on(orca, sandeel) [rule 2]", rendered)
        @test occursin("feeds_on(orca, grey_seal) [EDB]", rendered)

        # Missing fact returns nothing
        @test explain(res, :depends_on, :sandeel, :orca) === nothing
        @test derivation_tree(res, fact(:nonexistent, 1)) === nothing

        # Minimal-depth guarantee when both short and long derivation paths exist
        shortcut_src = """
        edge(a, d).
        edge(a, b).
        edge(b, c).
        edge(c, d).
        reach(X, Y) :- edge(X, Y).
        reach(X, Z) :- reach(X, Y), edge(Y, Z).
        """
        res_sc = evaluate(shortcut_src; track_provenance = true)
        sc_tree = explain(res_sc, :reach, :a, :d)
        @test proof_depth(sc_tree) == 1 # direct 1-hop path wins over 3-hop path
        @test edb_leaves(sc_tree) == [fact(:edge, :a, :d)]

        # 0-body negated rule provenance
        res_prop = evaluate("default_mode() :- \\+ override()."; track_provenance = true)
        pnode = explain(res_prop, :default_mode)
        @test pnode.rule_index == 1
        @test isempty(pnode.premises)
        @test proof_depth(pnode) == 1
        @test isempty(edb_leaves(pnode))

        # Calling explain without track_provenance = true throws ArgumentError
        res_notrack = evaluate(src; track_provenance = false)
        @test_throws ArgumentError explain(res_notrack, :depends_on, :orca, :sandeel)
        @test_throws ArgumentError derivation_tree(res_notrack, fact(:feeds_on, :orca, :grey_seal))
    end
end
