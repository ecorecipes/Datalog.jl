using JET: JET

@testset "JET static analysis" begin
    JET.test_package(
        Datalog;
        target_modules = (Datalog,),
        toplevel_logger = nothing,
    )
end
