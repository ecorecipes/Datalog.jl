function _check_oracle_parity(src::AbstractString; track_provenance::Bool = false)
    prog = parse_datalog(src)
    res = evaluate(prog; track_provenance = track_provenance)
    expected = _naive_oracle(prog)
    actual = Set(facts(res))
    @test actual == expected
    return res
end

@testset "Semi-Naive Evaluation & Naive Oracle Parity" begin
    @testset "Transitive closure: chains, diamonds, cycles, disconnected graphs" begin
        # 1. Chain (linear and non-linear recursion)
        chain_src = """
        edge(a, b).
        edge(b, c).
        edge(c, d).
        edge(d, e).
        reach(X, Y) :- edge(X, Y).
        reach(X, Z) :- reach(X, Y), reach(Y, Z).
        """
        res_chain = _check_oracle_parity(chain_src; track_provenance = true)
        @test length(facts(res_chain, :reach)) == 10 # 4*5/2
        @test has_fact(res_chain, :reach, :a, :e)
        @test !has_fact(res_chain, :reach, :e, :a)

        # 2. Diamond
        diamond_src = """
        edge(a, b).
        edge(a, c).
        edge(b, d).
        edge(c, d).
        reach(X, Y) :- edge(X, Y).
        reach(X, Z) :- reach(X, Y), edge(Y, Z).
        """
        res_dia = _check_oracle_parity(diamond_src; track_provenance = true)
        @test has_fact(res_dia, :reach, :a, :d)
        @test length(facts(res_dia, :reach)) == 5

        # 3. Directed cycle + self-loop (must terminate at fixpoint!)
        cycle_src = """
        edge(a, b).
        edge(b, c).
        edge(c, a).
        edge(d, d).
        reach(X, Y) :- edge(X, Y).
        reach(X, Z) :- reach(X, Y), reach(Y, Z).
        self_loop(X) :- edge(X, X).
        in_cycle(X) :- reach(X, X).
        """
        res_cyc = _check_oracle_parity(cycle_src)
        @test length(facts(res_cyc, :reach)) == 10 # 3*3 on {a,b,c} + (d,d)
        @test facts(res_cyc, :self_loop) == [(:d,)]
        @test facts(res_cyc, :in_cycle) == [(:a,), (:b,), (:c,), (:d,)]

        # 4. Disconnected components
        disc_src = """
        edge(a, b).
        edge(b, c).
        edge(x, y).
        node(a). node(b). node(c). node(x). node(y). node(z).
        reach(X, Y) :- edge(X, Y).
        reach(X, Z) :- reach(X, Y), edge(Y, Z).
        same_comp(X, Y) :- reach(X, Y).
        same_comp(X, Y) :- reach(Y, X).
        has_out(X) :- edge(X, _).
        has_in(X) :- edge(_, X).
        isolated(X) :- node(X), \\+ has_out(X), \\+ has_in(X).
        """
        res_disc = _check_oracle_parity(disc_src)
        @test !has_fact(res_disc, :reach, :a, :x)
        @test facts(res_disc, :isolated) == [(:z,)]

        # 5. Larger 40-node transitive chain (tests indexing & semi-naive speed)
        lines = String["edge(n$(i), n$(i + 1))." for i in 0:39]
        push!(lines, "reach(X, Y) :- edge(X, Y).")
        push!(lines, "reach(X, Z) :- reach(X, Y), reach(Y, Z).")
        res_big = evaluate(join(lines, "\n"))
        @test length(facts(res_big, :reach)) == div(40 * 41, 2) # 820
        @test has_fact(res_big, :reach, :n0, :n40)
        # Non-linear doubling converges in O(log n) iterations (ceil(log2(40)) + 2 = 8)
        @test res_big.iterations[0] <= 10
    end

    @testset "Marine food web (14 species, transitive depends_on, shares_prey_with)" begin
        food_web = """
        % 14-species North Sea / Scottish marine food web
        species(orca).
        species(grey_seal).
        species(harbour_seal).
        species(cod).
        species(haddock).
        species(mackerel).
        species(puffin).
        species(gannet).
        species(herring).
        species(sandeel).
        species(sprat).
        species(krill).
        species(copepod).
        species(phytoplankton).

        feeds_on(orca, grey_seal).
        feeds_on(orca, harbour_seal).
        feeds_on(grey_seal, cod).
        feeds_on(grey_seal, sandeel).
        feeds_on(harbour_seal, cod).
        feeds_on(harbour_seal, herring).
        feeds_on(cod, haddock).
        feeds_on(cod, sandeel).
        feeds_on(cod, herring).
        feeds_on(haddock, sandeel).
        feeds_on(haddock, krill).
        feeds_on(mackerel, herring).
        feeds_on(mackerel, sprat).
        feeds_on(mackerel, copepod).
        feeds_on(puffin, sandeel).
        feeds_on(puffin, sprat).
        feeds_on(gannet, mackerel).
        feeds_on(gannet, herring).
        feeds_on(herring, copepod).
        feeds_on(herring, krill).
        feeds_on(sandeel, copepod).
        feeds_on(sprat, copepod).
        feeds_on(krill, phytoplankton).
        feeds_on(copepod, phytoplankton).

        % Transitive energetic dependence
        depends_on(X, Y) :- feeds_on(X, Y).
        depends_on(X, Z) :- depends_on(X, Y), depends_on(Y, Z).

        % Symmetric non-reflexive competition for shared prey
        shares_prey_with(X, Y) :- feeds_on(X, P), feeds_on(Y, P), X != Y.

        % Apex predators (eat something, eaten by nothing) & basal producers
        has_predator(Y) :- feeds_on(_, Y).
        has_prey(X) :- feeds_on(X, _).
        apex_predator(X) :- species(X), has_prey(X), \\+ has_predator(X).
        basal_species(X) :- species(X), \\+ has_prey(X).
        """
        res = _check_oracle_parity(food_web; track_provenance = true)

        @test length(facts(res, :species)) == 14
        @test has_fact(res, :depends_on, :orca, :phytoplankton)
        @test has_fact(res, :depends_on, :gannet, :phytoplankton)
        @test !has_fact(res, :depends_on, :phytoplankton, :orca)

        # Symmetry and irreflexivity of shares_prey_with
        shared = facts(res, :shares_prey_with)
        @test (:cod, :puffin) in shared
        @test (:puffin, :cod) in shared
        @test all(t -> t[1] != t[2], shared)
        for (x, y) in shared
            @test (y, x) in shared
        end

        @test facts(res, :apex_predator) == [(:gannet,), (:orca,), (:puffin,)]
        @test facts(res, :basal_species) == [(:phytoplankton,)]
    end

    @testset "UK ash dieback risk triage (obligate + status + numeric threshold > 70)" begin
        ash_src = """
        % UK ash dieback (Hymenoscyphus fraxineus) conservation triage
        associated(ash_moth, fraxinus_excelsior, obligate).
        associated(ash_lichen, fraxinus_excelsior, obligate).
        associated(bark_beetle, fraxinus_excelsior, high).
        associated(wood_mouse, fraxinus_excelsior, facultative).

        conservation_status(ash_moth, endangered).
        conservation_status(ash_lichen, vulnerable).
        conservation_status(bark_beetle, endangered).
        conservation_status(wood_mouse, least_concern).

        site_survey(1, "Wytham Woods", fraxinus_excelsior, 82.5).
        site_survey(2, "Epping Forest", fraxinus_excelsior, 70.0).
        site_survey(3, "Kielder Forest", fraxinus_excelsior, 71).
        site_survey(4, "Cairngorms", fraxinus_excelsior, 45.2).

        present_at(ash_moth, "Wytham Woods").
        present_at(ash_lichen, "Kielder Forest").
        present_at(ash_moth, "Cairngorms").
        present_at(bark_beetle, "Wytham Woods").

        % Species-level critical extinction triage
        threatened_status(endangered).
        threatened_status(vulnerable).
        critical_extinction(Sp) :-
            associated(Sp, fraxinus_excelsior, obligate),
            conservation_status(Sp, St),
            threatened_status(St).

        % Severe outbreak sites (> 70% canopy infection; tests both Int and Float64 vs Int 70)
        severe_site(Site, Pct) :-
            site_survey(_, Site, fraxinus_excelsior, Pct),
            Pct > 70.

        % Urgent intervention sites: severe outbreak AND hosts a critical species
        urgent_action(Site, Sp) :-
            severe_site(Site, _),
            present_at(Sp, Site),
            critical_extinction(Sp).

        % Monitored but non-severe sites
        is_severe_site(Site) :- severe_site(Site, _).
        watch_site(Site) :-
            site_survey(_, Site, fraxinus_excelsior, _),
            \\+ is_severe_site(Site).
        """
        res = _check_oracle_parity(ash_src; track_provenance = true)

        @test facts(res, :critical_extinction) == [(:ash_lichen,), (:ash_moth,)]
        @test facts(res, :severe_site) == [(("Kielder Forest", 71)), (("Wytham Woods", 82.5))]
        @test facts(res, :urgent_action) ==
            [("Kielder Forest", :ash_lichen), ("Wytham Woods", :ash_moth)]
        @test facts(res, :watch_site) == [("Cairngorms",), ("Epping Forest",)]
    end

    @testset "Multi-stratum negation-as-failure (2, 3, and 4 strata)" begin
        # 2 strata: unreachable nodes from a source
        unreach_src = """
        node(a). node(b). node(c). node(d). node(e).
        edge(a, b). edge(b, c). edge(d, e).
        source(a).
        reachable(X) :- source(X).
        reachable(Y) :- reachable(X), edge(X, Y).
        unreachable(X) :- node(X), \\+ reachable(X).
        """
        res_u = _check_oracle_parity(unreach_src)
        @test facts(res_u, :unreachable) == [(:d,), (:e,)]
        @test strata(res_u)[(:reachable, 1)] == 0
        @test strata(res_u)[(:unreachable, 1)] == 1

        # 3 strata: layered acyclic game / cascading triage
        three_src = """
        node(n1). node(n2). node(n3). node(n4).
        move(n1, n2). move(n2, n3). move(n3, n4).
        has_move(X) :- move(X, _).
        terminal(X) :- node(X), \\+ has_move(X).          % stratum 1: {n4}
        win_in_1(X) :- move(X, Y), terminal(Y).           % stratum 1: {n3}
        safe_from_win1(X) :- node(X), \\+ win_in_1(X), \\+ terminal(X). % stratum 2: {n1, n2}
        """
        res_3 = _check_oracle_parity(three_src)
        @test facts(res_3, :terminal) == [(:n4,)]
        @test facts(res_3, :win_in_1) == [(:n3,)]
        @test facts(res_3, :safe_from_win1) == [(:n1,), (:n2,)]
        @test strata(res_3)[(:safe_from_win1, 1)] == 2

        # 4 strata: cascading 4-level exclusion
        four_src = """
        item(a). item(b). item(c). item(d).
        tier0(a).
        tier1(X) :- item(X), \\+ tier0(X), X != c, X != d. % {b} (stratum 1)
        tier2(X) :- item(X), \\+ tier0(X), \\+ tier1(X), X != d. % {c} (stratum 2)
        tier3(X) :- item(X), \\+ tier0(X), \\+ tier1(X), \\+ tier2(X). % {d} (stratum 3)
        """
        res_4 = _check_oracle_parity(four_src)
        @test facts(res_4, :tier1) == [(:b,)]
        @test facts(res_4, :tier2) == [(:c,)]
        @test facts(res_4, :tier3) == [(:d,)]
        @test strata(res_4)[(:tier3, 1)] == 3

        # Propositional 0-body negated rule
        prop_src = """
        default_active() :- \\+ override().
        fallback() :- default_active(), \\+ emergency().
        """
        res_p = _check_oracle_parity(prop_src)
        @test has_fact(res_p, :default_active)
        @test has_fact(res_p, :fallback)

        prop_src2 = """
        override().
        default_active() :- \\+ override().
        """
        res_p2 = _check_oracle_parity(prop_src2)
        @test !has_fact(res_p2, :default_active)
    end

    @testset "Multi-arity predicates (0, 1, 2, 3, 4) and constraint edge cases" begin
        multi_arity = """
        % Arities 0, 1, 2, 3, 4 + overloaded predicate name p/1 and p/2
        enabled().
        tag(alpha).
        tag(beta).
        pair(alpha, 10).
        pair(beta, 25).
        obs(1, "north", alpha, 12.5).
        obs(2, "south", beta, 25.0).
        obs(3, "east", alpha, -3.5).
        obs(4, "north", alpha, 9.5).

        p(X) :- tag(X).
        p(X, N) :- pair(X, N), enabled().
        qualified(ID, Region, Tag, Score) :-
            obs(ID, Region, Tag, Score),
            pair(Tag, Cap),
            Score <= Cap,
            Score >= -5,
            Region < "south".
        alert() :- qualified(_, _, _, _).
        """
        res = _check_oracle_parity(multi_arity)

        @test has_fact(res, :alert)
        @test facts(res, :alert) == [()]
        @test facts(res, :p; arity = 1) == [(:alpha,), (:beta,)]
        @test facts(res, :p; arity = 2) == [(:alpha, 10), (:beta, 25)]
        @test length(facts(res, :p)) == 4
        @test facts(res, :qualified) == [(3, "east", :alpha, -3.5), (4, "north", :alpha, 9.5)]

        # Symbol, Bool, and mixed-type ordering constraints
        cmp_src = """
        sym(b). sym(a). sym(c).
        flag(false). flag(true).
        mixed(1). mixed("x"). mixed(true).
        sym_lt(X, Y) :- sym(X), sym(Y), X < Y.
        sym_le(X, Y) :- sym(X), sym(Y), X <= Y.
        bool_lt(X, Y) :- flag(X), flag(Y), X < Y.
        mixed_gt(X) :- mixed(X), X > 0.
        """
        res_cmp = _check_oracle_parity(cmp_src)
        @test facts(res_cmp, :sym_lt) == [(:a, :b), (:a, :c), (:b, :c)]
        @test length(facts(res_cmp, :sym_le)) == 6
        @test facts(res_cmp, :bool_lt) == [(false, true)]
        # Bool and String are NOT ordered against Int 0, only Int 1 > 0 passes
        @test facts(res_cmp, :mixed_gt) == [(1,)]
    end

    @testset "Iteration limits, EDB/IDB separation, and edge cases" begin
        chain = """
        edge(a, b). edge(b, c). edge(c, d). edge(d, e).
        reach(X, Y) :- edge(X, Y).
        reach(X, Z) :- reach(X, Y), edge(Y, Z).
        """
        @test_throws ArgumentError evaluate(chain; max_iterations = 0)
        err = try
            evaluate(chain; max_iterations = 2)
            nothing
        catch e
            e
        end
        @test err isa DatalogIterationLimitError
        @test err.stratum == 0
        @test err.max_iterations == 2
        @test occursin("DatalogIterationLimitError", sprint(showerror, err))

        # Non-recursive stratum succeeds with max_iterations = 1
        nonrec = evaluate("a(1). a(2). b(X) :- a(X)."; max_iterations = 1)
        @test facts(nonrec, :b) == [(1,), (2,)]
        @test nonrec.iterations[0] == 1

        # EDB vs derived facts separation when predicate has both EDB and IDB facts
        mixed_edb = evaluate(
            """
            reach(a, b).
            edge(b, c).
            reach(X, Z) :- reach(X, Y), edge(Y, Z).
            """
        )
        @test edb_facts(mixed_edb) == [fact(:edge, :b, :c), fact(:reach, :a, :b)]
        @test derived_facts(mixed_edb) == [fact(:reach, :a, :c)]
        @test derived_facts(mixed_edb, :reach) == [(:a, :c)]
        @test derived_facts(mixed_edb, :reach; arity = 2) == [(:a, :c)]
        @test isempty(derived_facts(mixed_edb, :edge))

        # Empty program
        res_empty = evaluate(DatalogProgram())
        @test isempty(facts(res_empty))
        @test isempty(derived_facts(res_empty))
        @test occursin("DatalogResult(", string(res_empty))
    end

    @testset "Mutual recursion, repeated vars, recursive stratum with negation, strict typing" begin
        # 1. Mutual positive recursion (even/odd path parity on a 5-cycle + tail)
        mutual_src = """
        edge(a, b). edge(b, c). edge(c, d). edge(d, e). edge(e, b).
        odd_path(X, Y) :- edge(X, Y).
        even_path(X, Z) :- odd_path(X, Y), edge(Y, Z).
        odd_path(X, Z) :- even_path(X, Y), edge(Y, Z).
        """
        res_mut = _check_oracle_parity(mutual_src; track_provenance = true)
        @test has_fact(res_mut, :odd_path, :a, :b)
        @test has_fact(res_mut, :even_path, :a, :c)
        @test has_fact(res_mut, :odd_path, :a, :d)
        @test has_fact(res_mut, :even_path, :a, :e)

        # 2. Recursive stratum whose rules also check a lower-stratum negated predicate
        rec_neg_src = """
        edge(a, b). edge(b, c). edge(c, d). edge(a, x). edge(x, d).
        hazard(c).
        blocked(X) :- hazard(X).
        safe_reach(X, Y) :- edge(X, Y), \\+ blocked(X), \\+ blocked(Y).
        safe_reach(X, Z) :- safe_reach(X, Y), edge(Y, Z), \\+ blocked(Z).
        """
        res_rn = _check_oracle_parity(rec_neg_src; track_provenance = true)
        @test has_fact(res_rn, :safe_reach, :a, :d) # via a -> x -> d
        @test !has_fact(res_rn, :safe_reach, :a, :c)
        @test !has_fact(res_rn, :safe_reach, :b, :d)
        @test edb_leaves(explain(res_rn, :safe_reach, :a, :d)) ==
            [fact(:edge, :a, :x), fact(:edge, :x, :d)]

        # 3. Repeated variables within a single atom + multi-head rule + empty negated predicate
        rep_src = """
        tri(a, b, a).
        tri(a, b, c).
        tri(d, d, d).
        diag_a(X, Y), diag_b(Y, X) :- tri(X, Y, X), \\+ never_defined(X).
        all_same(X) :- tri(X, X, X).
        """
        res_rep = _check_oracle_parity(rep_src)
        @test facts(res_rep, :diag_a) == [(:a, :b), (:d, :d)]
        @test facts(res_rep, :diag_b) == [(:b, :a), (:d, :d)]
        @test facts(res_rep, :all_same) == [(:d,)]

        # 4. Type-strict unification vs cross-type numeric ordering in rules
        strict_src = """
        p(1).
        p(1.0).
        p(true).
        q(1).
        q(1.5).
        joined(X) :- p(X), q(X).
        strict_lt(X, Y) :- p(X), q(Y), X < Y.
        """
        res_st = _check_oracle_parity(strict_src)
        # Only Int(1) unifies between p and q (not Float64(1.0) or Bool(true))
        @test facts(res_st, :joined) == [(1,)]
        # Both Int(1) < 1.5 and Float64(1.0) < 1.5 succeed; Bool(true) < 1.5 is false
        @test facts(res_st, :strict_lt) == [(1, 1.5), (1.0, 1.5)]
    end
end
