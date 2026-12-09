@testset "Core IR, Value Semantics, and Parser" begin
    @testset "Const type-strict equality and hashing" begin
        c_int = Const(1)
        c_flt = Const(1.0)
        c_bool = Const(true)
        c_sym = Const(:a)
        c_str = Const("a")

        @test c_int == Const(Int32(1))
        @test c_flt == Const(Float32(1.0))
        @test Const(-0.0) == Const(0.0)
        @test isequal(Const(-0.0), Const(0.0))
        @test hash(Const(-0.0)) == hash(Const(0.0))
        @test Const(SubString("hello", 1:5)) == Const("hello")
        @test Const(c_int) === c_int

        # Strict type separation: no Int/Float64/Bool collision
        @test c_int != c_flt
        @test !isequal(c_int, c_flt)
        @test c_bool != c_int
        @test !isequal(c_bool, c_int)
        @test c_bool != c_flt
        @test c_sym != c_str

        s = Set{AbstractDatalogTerm}([c_int, c_flt, c_bool, c_sym, c_str])
        @test length(s) == 5
        @test c_int in s && c_flt in s && c_bool in s

        # Fact equality is also type-strict
        @test fact(:p, 1) != fact(:p, 1.0)
        @test fact(:p, true) != fact(:p, 1)
        @test fact(:p, -0.0) == fact(:p, 0.0)
        @test length(Set([fact(:p, 1), fact(:p, 1.0), fact(:p, true)])) == 3

        # Unsupported constant type rejected
        @test_throws ArgumentError fact(:p, [1, 2])
    end

    @testset "Terms, Atoms, Constraints, Rules, Programs" begin
        v = Var(:X)
        @test Var("X") == v
        @test string(v) == "X"
        @test string(Wildcard()) == "_"
        @test string(Const(:orca)) == "orca"
        @test string(Const("St Andrews")) == "\"St Andrews\""
        @test string(Const(true)) == "true"

        a1 = atom(:feeds_on, Var(:X), :grey_seal)
        @test !a1.negated
        @test arity(a1) == 2
        @test string(a1) == "feeds_on(X, grey_seal)"

        n1 = neg(:controlled, Var(:X))
        @test n1.negated
        @test n1 == neg(atom(:controlled, Var(:X)))
        @test string(n1) == "\\+ controlled(X)"

        c1 = Constraint(Symbol("\\=="), Var(:X), Var(:Y))
        @test c1.op === :!=
        @test c1 == Constraint(:!=, Var(:X), Var(:Y))
        @test Constraint(:(=), Var(:X), 1).op === :(==)
        @test_throws ArgumentError Constraint(:~, Var(:X), Var(:Y))

        # Wildcards inside Rule are normalized to unique fresh variables
        r = Rule(atom(:prey, Var(:P)), [atom(:feeds_on, Wildcard(), Var(:P))])
        @test r.body[1].args[1] isa Var
        @test r.body[1].args[1] != Var(:P)

        r2 = Rule(
            atom(:p, Var(:X)),
            [atom(:q, Var(:X), Wildcard(), Wildcard())],
        )
        @test r2.body[1].args[2] isa Var
        @test r2.body[1].args[3] isa Var
        @test r2.body[1].args[2] != r2.body[1].args[3]

        # Program incremental API and multi-head rule normalization
        prog = DatalogProgram()
        add_fact!(prog, :a, 1)
        add_fact!(prog, fact(:a, 1)) # duplicate ignored
        add_facts!(prog, [fact(:a, 2), fact(:b, :x)])
        @test length(edb_facts(prog)) == 3
        add_rule!(prog, [atom(:h1, Var(:X)), atom(:h2, Var(:X))], [atom(:a, Var(:X))])
        @test length(prog.rules) == 2
        @test prog.rules[1].head == atom(:h1, Var(:X))
        @test prog.rules[2].head == atom(:h2, Var(:X))
        @test_throws ArgumentError add_rule!(prog, Atom[], [atom(:a, Var(:X))])
        @test occursin("DatalogProgram(", string(prog))
    end

    @testset "Parser syntax coverage" begin
        src = """
        % Line comment with % and punctuation — UTF-8 ok!
        # Hash comment with 100% and . dots
        feeds_on(orca, grey_seal).
        survey(1, "St Andrews % #1", blue_mussel, 342, 3.14, -2.5e-1, true, false).
        site('Firth of Forth', "line1\\nline2\\t\\"quoted\\"").
        alarm().
        flag.

        % Single-head, multi-head, negation variants, constraints, wildcards, ?var
        depends_on(X, Y) :- feeds_on(X, Y).
        h1(X), h2(X) :- feeds_on(X, _).
        u1(X) :- feeds_on(X, _), \\+ controlled(X).
        u2(X) :- feeds_on(X, _), \\+controlled(X).
        u3(X) :- feeds_on(X, _), not controlled(X).
        u4(X) :- feeds_on(X, _), not(controlled(X)).
        cmp(X, Y) :- feeds_on(X, Y), X != Y, X \\== Y, Y == grey_seal.
        num(ID) :- survey(ID, _, _, N, F, _, _, _), N >= 100, N > 70, F <= 4.0, F < 5, ID >= -3.
        qvar(?a) :- feeds_on(?a, _).
        """
        prog = parse_datalog(src)
        @test length(edb_facts(prog)) == 5
        @test fact(:feeds_on, :orca, :grey_seal) in edb_facts(prog)
        @test fact(:survey, 1, "St Andrews % #1", :blue_mussel, 342, 3.14, -0.25, true, false) in
            edb_facts(prog)
        @test fact(:site, "Firth of Forth", "line1\nline2\t\"quoted\"") in edb_facts(prog)
        @test fact(:alarm) in edb_facts(prog)
        @test fact(:flag) in edb_facts(prog)
        # 1 + 2 (multi-head) + 4 (negation) + 1 (cmp) + 1 (num) + 1 (qvar) = 10 rules
        @test length(prog.rules) == 10
        @test (:alarm, 0) in predicates(prog)
        @test (:survey, 8) in predicates(prog)

        # Query parser
        qa, qc = parse_query("?- feeds_on(X, _), \\+ controlled(X), X != orca.")
        @test length(qa) == 2
        @test qa[1].args[2] == Wildcard()
        @test qa[2].negated
        @test length(qc) == 1
        @test qc[1] == Constraint(:!=, Var(:X), :orca)

        qa2, qc2 = parse_query("feeds_on(X, Y)")
        @test length(qa2) == 1 && isempty(qc2)
    end

    @testset "Parser error diagnostics" begin
        @test_throws DatalogParseError parse_datalog("feeds_on(orca, grey_seal)") # missing '.'
        @test_throws DatalogParseError parse_datalog("p(X) :- .") # empty body
        @test_throws DatalogParseError parse_datalog("p(X).") # variable in ground fact
        @test_throws DatalogParseError parse_datalog("p(_).") # wildcard in ground fact
        @test_throws DatalogParseError parse_datalog("\\+ p(a).") # negated fact
        @test_throws DatalogParseError parse_datalog("p(a), q(b).") # multi-fact without :-
        @test_throws DatalogParseError parse_datalog("p(\"unterminated).")
        @test_throws DatalogParseError parse_datalog("p(a) : q(a).")
        @test_throws DatalogParseError parse_datalog("p(a) :- q(a), !r(a).")
        @test_throws DatalogParseError parse_datalog("p(a) :- q(a), \\x r(a).")
        @test_throws DatalogParseError parse_datalog("p(@).")
        @test_throws DatalogParseError parse_query("")

        err = try
            parse_datalog("a(1).\nb(2)\nc(3).")
            nothing
        catch e
            e
        end
        @test err isa DatalogParseError
        @test err.line == 3
        msg = sprint(showerror, err)
        @test occursin("DatalogParseError", msg)
    end
end
