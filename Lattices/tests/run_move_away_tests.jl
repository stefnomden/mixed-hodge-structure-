# Standalone runner. It loads only the four required implementation files,
# avoiding include.jl, which currently runs other suites as a side effect.
#
# In a fresh Julia session:
#   include("/absolute/path/to/run_move_away_tests.jl")
# From a terminal:
#   julia --startup-file=no run_move_away_tests.jl /path/to/Lattices
# Optional: MOVE_AWAY_TEST_GROUPS=finite,infinity

let
  default_dir = "/Users/stefnomden/period_relations/Lattices"
  source_dir = abspath(isempty(ARGS) ? get(ENV, "LATTICES_DIR", default_dir) : first(ARGS))
  files = ("types.jl", "PuncturedMarkedCurve.jl", "GeometricPoint.jl",
    "GeometricPointDivisor.jl")
  for file in files
    isfile(joinpath(source_dir, file)) || error("Missing implementation file: $(joinpath(source_dir, file))")
  end
  implementation = Module(gensym(:MoveAwayImplementation))
  Core.eval(implementation, :(using Hecke, AbstractAlgebra, Nemo))
  for file in files
    Base.include(implementation, joinpath(source_dir, file))
  end
  if !isdefined(@__MODULE__, :MoveAwayTests)
    include(joinpath(@__DIR__, "move_away_test.jl"))
  end
  selection = get(ENV, "MOVE_AWAY_TEST_GROUPS", "")
  groups = isempty(strip(selection)) ? MoveAwayTests.GROUPS :
    Tuple(Symbol(strip(group)) for group in split(selection, ','))
  println("Testing moving functions from ", source_dir)
  MoveAwayTests.runtests(implementation; groups)
end
