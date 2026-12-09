@testset "Range-Restriction Safety and Stratification" begin
    @testset "Safety violations throw DatalogSafetyError" begin
        # 1. Unsafe head variable
        p_head = parse_datalog("a(1).\np(X, Y) :- a(X).")
        err = try
            check_safety(p_head)
            nothing
        catch e
            e
        end
        @test err isa DatalogSafetyError
        @test err.rule_index == 1
        @test err.variable === :Y
        @test occursin("Y", sprint(showerror, err))
        @test_throws DatalogSafetyError evaluate(p_head)

        # 2. Unsafe variable in negated body atom
        p_neg = parse_datalog("a(1).\np(X) :- a(X), \\+ b(X, Z).")
        err_neg = try
            check_safety(p_neg)
            nothing
        catch e
            e
        end
        @test err_neg isa DatalogSafetyError
        @test err_neg.variable === :Z
        @test_throws DatalogSafetyError evaluate(p_neg)

        # 3. Unsafe variable in constraint
        p_con = parse_datalog("a(1).\np(X) :- a(X), X != W.")
        err_con = try
            check_safety(p_con)
            nothing
        catch e
            e
        end
        @test err_con isa DatalogSafetyError
        @test err_con.variable === :W
        @test_throws DatalogSafetyError evaluate(p_con)

        # 4. Negated head atom (via IR and via parser)
        prog_nh = DatalogProgram()
        add_rule!(prog_nh, Rule(neg(:p, Var(:X)), [atom(:q, Var(:X))]))
        err_nh = try
            check_safety(prog_nh)
            nothing
        catch e
            e
        end
        @test err_nh isa DatalogSafetyError
        @test err_nh.variable === nothing

        p_nh_text = parse_datalog("q(a).\n\\+ p(X) :- q(X).")
        @test_throws DatalogSafetyError evaluate(p_nh_text)

        # 5. Wildcard in negated body atom or head becomes fresh var and fails safety
        @test_throws DatalogSafetyError evaluate("a(1).\np(X) :- a(X), \\+ b(X, _).")
        @test_throws DatalogSafetyError evaluate("a(1).\np(X, _) :- a(X).")

        # 6. Safe ground rule with only negated body atom (vacuously safe)
        p_vac = parse_datalog("default_mode() :- \\+ override().")
        @test check_safety(p_vac) === nothing
    end

    @testset "Unstratifiable programs throw UnstratifiableProgramError" begin
        # 1. Direct self-negation
        p_self = parse_datalog(
            """
            q(a).
            p(X) :- q(X), \\+ p(X).
            """
        )
        err1 = try
            stratify(p_self)
            nothing
        catch e
            e
        end
        @test err1 isa UnstratifiableProgramError
        @test (:p, 1) in err1.cycle
        @test occursin("p/1", sprint(showerror, err1))
        @test_throws UnstratifiableProgramError evaluate(p_self)

        # 2. 2-cycle negative recursion: p -> -q -> p
        p_two = parse_datalog(
            """
            base(a).
            p(X) :- base(X), \\+ q(X).
            q(X) :- p(X).
            """
        )
        err2 = try
            stratify(p_two)
            nothing
        catch e
            e
        end
        @test err2 isa UnstratifiableProgramError
        @test (:p, 1) in err2.cycle && (:q, 1) in err2.cycle
        @test_throws UnstratifiableProgramError evaluate(p_two)

        # 3. 3-cycle negative recursion: a -> b -> -c -> a
        p_three = parse_datalog(
            """
            seed(x).
            a(X) :- b(X).
            b(X) :- seed(X), \\+ c(X).
            c(X) :- a(X).
            """
        )
        err3 = try
            stratify(p_three)
            nothing
        catch e
            e
        end
        @test err3 isa UnstratifiableProgramError
        @test (:a, 1) in err3.cycle && (:b, 1) in err3.cycle && (:c, 1) in err3.cycle
        @test_throws UnstratifiableProgramError evaluate(p_three)
    end

    @testset "Valid stratification invariants and multi-stratum assignment" begin
        # Empty program
        st_empty = stratify(DatalogProgram())
        @test st_empty.num_strata == 0
        @test isempty(st_empty.predicate_strata)

        # Positive-only program: all predicates at stratum 0
        p_pos = parse_datalog(
            """
            edge(a, b).
            edge(b, c).
            reach(X, Y) :- edge(X, Y).
            reach(X, Z) :- reach(X, Y), edge(Y, Z).
            """
        )
        s_pos = strata(p_pos)
        @test s_pos[(:edge, 2)] == 0
        @test s_pos[(:reach, 2)] == 0

        # 4-stratum chain: e (0) -> s1 (1) -> s2 (2) -> s3 (3)
        p_four = parse_datalog(
            """
            node(a).
            node(b).
            e(a).
            s1(X) :- node(X), \\+ e(X).
            s2(X) :- node(X), \\+ s1(X).
            s3(X) :- node(X), \\+ s2(X).
            """
        )
        st4 = stratify(p_four)
        @test st4.num_strata == 4
        @test st4.predicate_strata[(:e, 1)] == 0
        @test st4.predicate_strata[(:node, 1)] == 0
        @test st4.predicate_strata[(:s1, 1)] == 1
        @test st4.predicate_strata[(:s2, 1)] == 2
        @test st4.predicate_strata[(:s3, 1)] == 3

        # Same predicate name with different arities stratified independently!
        # p/2 negates p/1, which is completely stratifiable (no cycle on (pred, arity))
        p_arity = parse_datalog(
            """
            base(a, b).
            p(a).
            p(X, Y) :- base(X, Y), \\+ p(Y).
            """
        )
        st_ar = stratify(p_arity)
        @test st_ar.predicate_strata[(:p, 1)] == 0
        @test st_ar.predicate_strata[(:p, 2)] == 1
        res_ar = evaluate(p_arity)
        @test has_fact(res_ar, :p, :a, :b)
    end
end
