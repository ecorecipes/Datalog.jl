using Documenter
using Datalog

DocMeta.setdocmeta!(
    Datalog,
    :DocTestSetup,
    :(using Datalog);
    recursive = true,
)

pages = Any[
    "Home" => "index.md",
    "User Guide" => "guide.md",
    "API Reference" => "api.md",
]

has_commit = success(
    pipeline(
        `git -C $(@__DIR__) rev-parse HEAD`; stderr = devnull, stdout = devnull
    )
)
remote_kw = has_commit ?
    (; repo = Remotes.GitHub("ecorecipes", "Datalog.jl")) :
    (; remotes = nothing)

makedocs(;
    remote_kw...,
    modules = [Datalog],
    checkdocs = :exports,
    warnonly = false,
    sitename = "Datalog.jl",
    authors = "Simon Frost",
    format = Documenter.HTML(;
        prettyurls = get(ENV, "CI", "false") == "true",
        canonical = "https://ecorecipes.github.io/Datalog.jl",
        repolink = "https://github.com/ecorecipes/Datalog.jl",
        edit_link = "main",
        size_threshold_warn = 250_000,
        size_threshold = 400_000,
    ),
    pages = pages,
)

"--no-deploy" in ARGS || deploydocs(;
    repo = "github.com/ecorecipes/Datalog.jl.git",
    devbranch = "main",
)
