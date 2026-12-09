using Datalog
using Test

@testset "Datalog.jl" begin
    include("naive_oracle.jl")
    include("test_types_and_parser.jl")
    include("test_safety_and_stratification.jl")
    include("test_evaluation_and_oracle.jl")
    include("test_query_and_provenance.jl")
    include("test_docstrings.jl")
    include("test_aqua.jl")
    include("test_jet.jl")
end
