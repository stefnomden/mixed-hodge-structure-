# Tests for divisor lattices backed by GeometricPointDivisor, and LatticeHom.
# All indentation is two spaces. Load the implementation before including.
#
# Unlike suites that only define runtests, INCLUDING THIS FILE RUNS THE TESTS:
#   include("/Users/stefnomden/period_relations/Lattices/&tests/lattice_test.jl")
# Afterward, individual groups can be rerun with:
#   DivisorLatticeTests.runtests(Main; groups=(:constructors, :sublattices))
# Select groups for the initial include with LATTICE_TEST_GROUPS in ENV,
# e.g. ENV["LATTICE_TEST_GROUPS"] = "arithmetic,divisors"; unset it for all groups.
#
# Checked constructors are tested separately. Other groups use the public
# check=false constructor with known independent bases, so an independence
# check bug does not hide arithmetic and morphism tests. No implementation
# methods are replaced, and no failing tests are marked as expected-broken.
# Fixtures use fresh function fields and geometric points over QQBar.

module DivisorLatticeTests

using Hecke
using Test

const GROUPS = (:bindings, :constructors, :arithmetic, :divisors, :lazy_caches,
  :morphisms, :map_properties, :sublattices, :branches, :display)
const REJECTION = Union{ArgumentError, AssertionError}

function _curve(api, equation)
  K, x = rational_function_field(QQBar, :lattice_test_x; cached=false)
  _, y = polynomial_ring(K, :lattice_test_Y; cached=false)
  F, _ = function_field(equation(x, y), :lattice_test_y; cached=false)
  return api.punctured_marked_curve(F)
end

_divisor_vector(api, values...) = api.GeometricPointDivisor[values...]

function _fixture(api)
  C = _curve(api, (x, y) -> y - x)
  F = function_field(C)
  P, Q, R, O = C(0, 0), C(1, 1), C(2, 2), C(1, 1, 0)
  D1, D2, D3 = api.geometric_divisor.((P, Q, R))
  L = api.divisor_lattice(C, _divisor_vector(api, D1, D2); check=false)
  K = api.divisor_lattice(C, _divisor_vector(api, D1, D2, D3); check=false)
  Lother = api.divisor_lattice(C, _divisor_vector(api, D1, D2); check=false)
  Z = api.divisor_lattice(C, _divisor_vector(api); check=false)
  return (; C, F, P, Q, R, O, D1, D2, D3, L, K, Lother, Z)
end

function _check_divisor(api, v, C, expected)
  D = divisor(v)
  @test D isa api.GeometricPointDivisor
  D isa api.GeometricPointDivisor || return
  @test parent(D) === C
  @test function_field(D) === function_field(C)
  @test D == expected
  @test divisor(D) == divisor(expected)
end

function _bindings(api)
  for name in (:DivisorLattice, :DivisorLatticeElem, :GeometricPointDivisor,
    :LatticeHom, :divisor_lattice, :geometric_divisor, :sublattice, :curve)
    @test isdefined(api, name)
  end
  @test hasfield(api.DivisorLattice, :curve)
end

function _constructors(api)
  C = _curve(api, (x, y) -> y - x)
  P, Q, R = C(0, 0), C(1, 1), C(2, 2)
  D1, D2, D3 = api.geometric_divisor.((P, Q, R))
  generators = _divisor_vector(api, D1, D2)

  for explicit_curve in (false, true)
    @testset "Checked constructor, explicit curve=$explicit_curve" begin
      L = explicit_curve ? api.divisor_lattice(C, generators) :
        api.divisor_lattice(generators)
      @test L isa api.DivisorLattice
      @test rank(L) == 2
      @test api.curve(L) === C
      @test function_field(L) === function_field(C)
      @test basis(L) == generators
      @test all(D isa api.GeometricPointDivisor for D in basis(L))
      @test all(isnothing(D.ideal_divisor) for D in generators)
      @test all(isnothing(A.place) for A in (P, Q, R))
    end
  end

  @testset "Overlapping supports can be independent" begin
    L = api.divisor_lattice(C, _divisor_vector(api, D1 - D3, D2 - D3))
    @test rank(L) == 2
    @test divisor(L(1, -1)) == D1 - D2
    # On a rational curve P-Q is principal, but is a nonzero divisor.
    @test !iszero(L(1, -1))
    @test !iszero(divisor(L(1, -1)))
  end

  @testset "An independent basis need not be primitive" begin
    L = api.divisor_lattice(C, _divisor_vector(api, 2 * D1, 3 * D2))
    @test rank(L) == 2
    @test divisor(L(1, 1)) == 2 * D1 + 3 * D2
  end

  @testset "Dependent generators are rejected" begin
    for input in (_divisor_vector(api, D1, D1), _divisor_vector(api, 2 * D1, 3 * D1),
      _divisor_vector(api, D1, D2, D1 + D2), _divisor_vector(api, trivial_divisor(C)),
      _divisor_vector(api, D1, trivial_divisor(C)))
      @test_throws REJECTION api.divisor_lattice(C, input)
    end
    # These are different point objects with the same projective coordinates.
    same_Q = C(2, 2, 2)
    @test Q !== same_Q
    @test Q == same_Q
    @test_throws REJECTION api.divisor_lattice(C,
      _divisor_vector(api, D2, api.geometric_divisor(same_Q)))
  end

  @testset "Empty lattice retains its curve" begin
    Z = api.divisor_lattice(C, _divisor_vector(api))
    @test rank(Z) == 0
    @test isempty(basis(Z))
    @test api.curve(Z) === C
    @test function_field(Z) === function_field(C)
    @test iszero(zero(Z))
    @test size(coordinates(zero(Z))) == (1, 0)
    _check_divisor(api, zero(Z), C, trivial_divisor(C))
    @test_throws Union{ErrorException, ArgumentError} api.divisor_lattice(_divisor_vector(api))
  end

  @testset "Curve validation also applies with check=false" begin
    # Sharing the same field does not make two curve objects identical parents.
    other = api.punctured_marked_curve(function_field(C))
    foreign = _curve(api, (x, y) -> y - x)
    for bad_curve in (other, foreign), check in (false, true)
      bad = api.geometric_divisor(bad_curve(0, 0))
      @test_throws REJECTION api.divisor_lattice(C, _divisor_vector(api, bad); check)
      @test_throws REJECTION api.divisor_lattice(C, _divisor_vector(api, D1, bad); check)
    end
  end

  @testset "Unchecked construction does not ask ideal divisors for support" begin
    D = api.geometric_point_divisor(C, divisor(P))
    @test isnothing(D.support_and_coeff)
    L = api.divisor_lattice(C, _divisor_vector(api, D); check=false)
    @test rank(L) == 1
    @test api.curve(L) === C
    @test isnothing(D.support_and_coeff)
  end
end

function _arithmetic(api)
  (; C, F, L, K, Lother, Z) = _fixture(api)
  @test rank(L) == 2
  @test rank(K) == 3
  @test rank(Z) == 0
  @test function_field(L) === F
  @test function_field(Z) === F
  @test L(2, -1) == L([2, -1]) == L(ZZRingElem[2, -1]) == L(ZZ[2 -1])
  @test parent(L(2, -1)) === L
  @test api.curve(L(2, -1)) === C
  @test function_field(L(2, -1)) === F
  @test L(2, -1) != Lother(2, -1)
  @test coordinates(L(2, -1)) == ZZ[2 -1]
  @test L(1, 2) + L(3, -1) == L(4, 1)
  @test L(1, 2) - L(3, -1) == L(-2, 3)
  @test -L(1, 2) == L(-1, -2)
  @test 3 * L(1, 2) == L(1, 2) * 3 == L(3, 6)
  @test zero(L) == L(0, 0)
  @test zero(L(1, 2)) == zero(L)
  @test iszero(L(1, 2) - L(1, 2))
  @test iszero(zero(Z))
  @test size(coordinates(zero(Z))) == (1, 0)
  @test_throws REJECTION L(1, 2, 3)
  @test_throws REJECTION L(matrix(ZZ, 2, 1, [1, 2]))
  @test_throws REJECTION L(1, 2) + Lother(1, 2)
  @test_throws REJECTION L(1, 2) - Lother(1, 2)
end

function _divisors(api)
  @testset "Geometric-point divisor return type and cache" begin
    (; C, P, Q, L, Z, D1, D2) = _fixture(api)
    v = L(1, 2)
    @test isnothing(v.divisor_realisation)
    @test isnothing(v.divisor_summands)
    D = divisor(v)
    @test D isa api.GeometricPointDivisor
    @test parent(D) === C
    @test D[P] == 1
    @test D[Q] == 2
    @test degree(D) == 3
    @test divisor(v) === D
    @test isnothing(v.divisor_summands)
    # Check laziness before the independent raw-divisor oracle creates places.
    @test isnothing(D.ideal_divisor)
    @test isnothing(D1.ideal_divisor) && isnothing(D2.ideal_divisor)
    @test isnothing(P.place) && isnothing(Q.place)
    @test divisor(D) == divisor(P) + 2 * divisor(Q)
    _check_divisor(api, zero(Z), C, trivial_divisor(C))
  end

  for state in (:points, :ideals, :both)
    @testset "Basis divisors stored as $state" begin
      (; C, P, Q, D1, D2) = _fixture(api)
      if state === :ideals
        D1 = api.geometric_point_divisor(C, divisor(P))
        D2 = api.geometric_point_divisor(C, divisor(Q))
      elseif state === :both
        divisor(D1)
        divisor(D2)
      end
      L = api.divisor_lattice(C, _divisor_vector(api, D1, D2); check=false)
      D = divisor(L(2, -3))
      @test D isa api.GeometricPointDivisor
      @test parent(D) === C
      @test degree(D) == -1
      state === :ideals && @test isnothing(D.support_and_coeff)
      @test divisor(D) == 2 * divisor(P) - 3 * divisor(Q)
      @test iszero(divisor(zero(L)))
    end
  end
end

function _element_in_state(L, coords, state)
  v = L(coords)
  state === :coordinates && return v
  divisor(v)
  state === :realized && return v
  @assert state === :summands
  z = zero(L)
  divisor(z)
  return v + z
end

function _lazy_caches(api)
  (; C, L, D1, D2) = _fixture(api)
  @testset "Pending sums can be added and scaled" begin
    v, w = L(1, 2), L(3, -1)
    @test divisor(v) == D1 + 2 * D2
    @test divisor(w) == 3 * D1 - D2
    pending = v + w
    @test isnothing(pending.divisor_realisation)
    @test !isnothing(pending.divisor_summands)
    @test all(D isa api.GeometricPointDivisor for (D, _) in pending.divisor_summands)
    doubled = pending + pending
    @test isnothing(doubled.divisor_realisation)
    @test length(pending.divisor_summands) == 2
    @test length(doubled.divisor_summands) == 4
    _check_divisor(api, doubled, C, 8 * D1 + 2 * D2)
    z = 2 * pending - v
    @test z == L(7, 0)
    @test isnothing(z.divisor_realisation)
    @test !isnothing(z.divisor_summands)
    _check_divisor(api, z, C, 7 * D1)
    @test isnothing(z.divisor_summands)
    @test divisor(z) == divisor(L(7, 0))
    fallback = v + L(0, 1)
    @test isnothing(fallback.divisor_summands)
    _check_divisor(api, fallback, C, D1 + 3 * D2)
  end

  states = (:coordinates, :realized, :summands)
  for left in states, right in states
    @testset "Adding $left and $right" begin
      v = _element_in_state(L, [1, 2], left)
      w = _element_in_state(L, [3, -1], right)
      result = v + w
      @test coordinates(result) == ZZ[4 1]
      @test isnothing(result.divisor_realisation)
      @test isnothing(result.divisor_summands) ==
        (left === :coordinates || right === :coordinates)
      _check_divisor(api, result, C, 4 * D1 + D2)
      @test v == L(1, 2)
      @test w == L(3, -1)
    end
  end

  for state in states, n in (-2, 0, 3)
    @testset "Scaling $state by $n" begin
      v = _element_in_state(L, [1, -2], state)
      result = n * v
      @test result == L(n, -2 * n)
      @test isnothing(result.divisor_realisation)
      _check_divisor(api, result, C, n * D1 - (2 * n) * D2)
      @test divisor(result) === result.divisor_realisation
      @test isnothing(result.divisor_summands)
      @test v == L(1, -2)
    end
  end
end

function _morphisms(api)
  (; C, D1, D2, D3, L, K, Lother) = _fixture(api)
  A = ZZ[1 2 0; 0 1 1]
  B = ZZ[1 0; 0 1; 1 1]
  f = hom(L, K, A)
  g = hom(K, L, B)
  v = L(2, -1)

  @testset "Evaluation and geometric-point divisor realization" begin
    @test domain(f) === L
    @test codomain(f) === K
    @test f isa api.LatticeHom{typeof(L), typeof(K)}
    @test f.group_hom isa FinGenAbGroupHom
    @test matrix(f) == A
    @test f(v) == K(2, 3, -1)
    _check_divisor(api, f(v), C, 2 * D1 + 3 * D2 - D3)
    @test f(L(1, 2) + L(3, -1)) == f(L(1, 2)) + f(L(3, -1))
    @test f(3 * v) == 3 * f(v)
  end

  @testset "Composition applies the left map first" begin
    @test g(f(v)) == L(1, 2)
    @test domain(f * g) === L
    @test codomain(f * g) === L
    @test (f * g)(v) == g(f(v))
    @test matrix(f * g) == ZZ[1 2; 1 2]
    _check_divisor(api, (f * g)(v), C, D1 + 2 * D2)

    idL = hom(L, L, identity_matrix(ZZ, rank(L)))
    idK = hom(K, K, identity_matrix(ZZ, rank(K)))
    @test identity(L) == idL
    @test identity(K) == idK
    @test identity(L)(v) == v
    @test (idL * f)(v) == f(v)
    @test (f * idK)(v) == f(v)
  end

  @testset "Map arithmetic and equality" begin
    @test (2 * f)(v) == K(4, 6, -2)
    @test (f * 2)(v) == K(4, 6, -2)
    @test (-f)(v) == K(-2, -3, 1)
    @test (0 * f)(v) == zero(K)
    @test f == hom(L, K, [[1, 2, 0], [0, 1, 1]])
    @test f != hom(Lother, K, A)
    @test f != 2 * f
    Kother = api.divisor_lattice(C, api.GeometricPointDivisor[D1, D2, D3]; check=false)
    @test f != hom(L, Kother, A)
  end

  @testset "Dimensions and parent identity are checked" begin
    @test_throws REJECTION f(Lother(2, -1))
    @test_throws REJECTION hom(L, K, ZZ[1 0; 0 1])
    @test_throws REJECTION hom(L, K, [[1, 2, 0]])
    @test_throws REJECTION hom(L, K, [[1, 2, 0], [0, 1]])
    Kother = api.divisor_lattice(C, api.GeometricPointDivisor[D1, D2, D3]; check=false)
    @test_throws REJECTION f * hom(Kother, L, B)
    @test_throws REJECTION identity(L) * hom(Lother, K, A)
  end

  @testset "Constructing a map copies the supplied matrix" begin
    supplied = deepcopy(A)
    protected = hom(L, K, supplied)
    supplied[1, 1] = 99
    @test matrix(protected) == A
    @test protected(v) == K(2, 3, -1)
  end
end

function _map_properties(api)
  (; L, K, Z) = _fixture(api)
  f = hom(L, K, ZZ[1 2 0; 0 1 1])
  g = hom(K, L, ZZ[1 0; 0 1; 1 1])

  @testset "Injectivity and surjectivity over the integers" begin
    @test api.is_injective(f)
    @test !api.is_surjective(f)
    @test !api.is_injective(g)
    @test api.is_surjective(g)
    @test !api.is_injective(f * g)
    @test !api.is_surjective(f * g)

    # Full rank does not imply surjectivity for an integer lattice map.
    scaling = hom(L, L, ZZ[2 0; 0 3])
    @test api.is_injective(scaling)
    @test !api.is_surjective(scaling)
    @test !api.is_bijective(scaling)
    @test api.is_bijective(hom(L, L, ZZ[1 1; 0 1]))
    @test !api.is_injective(0 * f)
    @test !api.is_surjective(0 * f)
  end

  @testset "Maps from a zero lattice" begin
    from_zero = hom(Z, L, zero_matrix(ZZ, 0, 2))
    @test size(matrix(from_zero)) == (0, 2)
    @test api.is_injective(from_zero)
    @test !api.is_surjective(from_zero)
    @test from_zero(zero(Z)) == zero(L)
    @test hom(Z, L, Vector{Int}[]) == from_zero
  end

  @testset "Maps to a zero lattice" begin
    to_zero = hom(L, Z, zero_matrix(ZZ, 2, 0))
    @test size(matrix(to_zero)) == (2, 0)
    @test !api.is_injective(to_zero)
    @test api.is_surjective(to_zero)
    @test to_zero(L(2, -1)) == zero(Z)
    @test hom(L, Z, [Int[], Int[]]) == to_zero
  end

  @testset "Endomorphisms of the zero lattice" begin
    zero_to_zero = hom(Z, Z, zero_matrix(ZZ, 0, 0))
    @test size(matrix(zero_to_zero)) == (0, 0)
    @test api.is_bijective(zero_to_zero)
    @test identity(Z) == zero_to_zero
    @test zero_to_zero(zero(Z)) == zero(Z)
    @test hom(Z, Z, Vector{Int}[]) == zero_to_zero
    @test zero_to_zero * zero_to_zero == zero_to_zero
  end
end

function _sublattices(api)
  (; C, F, D1, D2, L, Lother, Z) = _fixture(api)

  @testset "Dependent generators preserve their integer span" begin
    # Retaining one independent input row would lose the gcd of 2 and 3.
    generators = [L(2, 0), L(3, 0)]
    snapshots = [deepcopy(coordinates(v)) for v in generators]
    S, inclusion = api.sublattice(L, generators)
    @test rank(S) == 1
    @test api.curve(S) === C
    @test function_field(S) === F
    @test domain(inclusion) === S
    @test codomain(inclusion) === L
    @test api.is_injective(inclusion)
    @test inclusion(S(1)) == L(1, 0)
    @test matrix(inclusion) == ZZ[1 0]
    _check_divisor(api, S(1), C, D1)
    @test all(coordinates(generators[i]) == snapshots[i] for i in eachindex(generators))
  end

  @testset "A full-rank sublattice need not be the whole lattice" begin
    S, inclusion = api.sublattice(L, [L(2, 0), L(0, 3), L(4, 3)])
    @test rank(S) == 2
    @test api.curve(S) === C
    @test matrix(inclusion) == ZZ[2 0; 0 3]
    @test api.is_injective(inclusion)
    @test !api.is_surjective(inclusion)
    @test inclusion(S(1, 1)) == L(2, 3)
    _check_divisor(api, S(1, 1), C, 2 * D1 + 3 * D2)
  end

  @testset "Zero generators can be mixed with nonzero generators" begin
    S, inclusion = api.sublattice(L, [zero(L), L(2, 0), L(3, 0), zero(L)])
    @test rank(S) == 1
    @test inclusion(S(1)) == L(1, 0)
    _check_divisor(api, S(1), C, D1)
  end

  @testset "Generators must belong to the supplied lattice" begin
    @test_throws REJECTION api.sublattice(L, [Lother(1, 0)])
    @test_throws REJECTION api.sublattice(L, [L(1, 0), Lother(0, 1)])
  end

  @testset "Empty generators retain the ambient curve" begin
    S, inclusion = api.sublattice(L, api.DivisorLatticeElem[])
    @test rank(S) == 0
    @test api.curve(S) === C
    @test function_field(S) === F
    @test domain(inclusion) === S
    @test codomain(inclusion) === L
    @test size(matrix(inclusion)) == (0, 2)
    @test api.is_injective(inclusion)
    @test !api.is_surjective(inclusion)
    @test inclusion(zero(S)) == zero(L)
    _check_divisor(api, zero(S), C, api.trivial_divisor(C))
  end

  @testset "All-zero generators give a zero lattice" begin
    S, inclusion = api.sublattice(L, [zero(L), zero(L)])
    @test rank(S) == 0
    @test api.curve(S) === C
    @test size(matrix(inclusion)) == (0, 2)
    @test inclusion(zero(S)) == zero(L)
    _check_divisor(api, zero(S), C, api.trivial_divisor(C))
  end

  @testset "Sublattices of a zero lattice" begin
    for generators in (api.DivisorLatticeElem[], [zero(Z)])
      @testset "$(length(generators)) supplied generators" begin
        S, inclusion = api.sublattice(Z, generators)
        @test rank(S) == 0
        @test api.curve(S) === C
        @test domain(inclusion) === S
        @test codomain(inclusion) === Z
        @test size(matrix(inclusion)) == (0, 0)
        @test api.is_bijective(inclusion)
        @test inclusion(zero(S)) == zero(Z)
        _check_divisor(api, zero(S), C, api.trivial_divisor(C))
      end
    end
  end
end

function _branches(api)
  C = _curve(api, (x, y) -> y^2 - x^2 * (x + 1))
  A, B = C(0, 0; index=1), C(0, 0; index=2)
  @test coordinates(A) == coordinates(B)
  @test A != B
  D1, D2 = api.geometric_divisor.((A, B))

  @testset "Distinct normalization branches are independent divisors" begin
    L = api.divisor_lattice(C, _divisor_vector(api, D1, D2))
    @test rank(L) == 2
    D = divisor(L(2, -1))
    @test D[A] == 2
    @test D[B] == -1
    @test degree(D) == 1
    @test divisor(D) == 2 * divisor(A) - divisor(B)
  end

  @testset "A second instance of the same branch is dependent" begin
    # Preserve the chosen place without depending on factorization order.
    Aagain = C(api.place(A))
    @test A !== Aagain
    @test A == Aagain
    @test_throws REJECTION api.divisor_lattice(C,
      _divisor_vector(api, D1, api.geometric_divisor(Aagain)))
  end
end

function _render(value)
  buffer = IOBuffer()
  escaped = mktemp() do _, stream
    redirect_stdout(stream) do
      show(buffer, value)
    end
    flush(stream)
    seekstart(stream)
    read(stream, String)
  end
  return (; text=String(take!(buffer)), escaped)
end

function _display(api)
  (; C, L, K, Z) = _fixture(api)
  f = hom(L, K, ZZ[1 2 0; 0 1 1])
  cases = (("lattice", L), ("zero lattice", Z), ("element", L(2, -1)),
    ("zero element", zero(Z)), ("morphism", f))
  for (label, value) in cases
    @testset "$label" begin
      rendered = _render(value)
      @test !isempty(strip(rendered.text))
      @test isempty(rendered.escaped)
      if label === "lattice"
        @test occursin("Lattice of rank 2", rendered.text)
        @test occursin(strip(sprint(show, C)), rendered.text)
      elseif label === "zero lattice"
        @test occursin("Zero lattice", rendered.text)
      elseif label === "morphism"
        @test occursin("Morphism of lattices from", rendered.text)
        @test occursin("Lattice of rank 2", rendered.text)
        @test occursin("Lattice of rank 3", rendered.text)
        @test occursin("Represented by matrix", rendered.text)
      end
    end
  end
end

function runtests(api::Module=Main; groups=GROUPS, verbose=true)
  selected = groups isa Symbol ? (groups,) : Tuple(groups)
  isempty(selected) && throw(ArgumentError("Select at least one test group"))
  unknown = setdiff(selected, GROUPS)
  isempty(unknown) || throw(ArgumentError("Unknown test groups: $(join(unknown, ", "))"))
  return @testset verbose=verbose "Divisor lattices and lattice morphisms" begin
    for group in selected
      @testset "$group" begin
        getfield(@__MODULE__, Symbol("_", group))(api)
      end
    end
  end
end

end # module

# Preserve the original lattice_test.jl behavior: include runs the tests.
let
  group_text = get(ENV, "LATTICE_TEST_GROUPS", "")
  groups = isempty(strip(group_text)) ? DivisorLatticeTests.GROUPS :
    Tuple(Symbol(strip(group)) for group in split(group_text, ','))
  DivisorLatticeTests.runtests(@__MODULE__; groups)
end
