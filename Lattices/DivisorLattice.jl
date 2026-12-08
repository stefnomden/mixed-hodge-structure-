function divisor_lattice(generators::Vector{GeometricPointDivisor})
  if isempty(generators)
    error("When there are no generating elements, please specify a curve")
  end
  C = parent(generators[1])
  return divisor_lattice(C,generators)
end

function divisor_lattice(
  C::PuncturedMarkedCurve, 
  generators::Vector{GeometricPointDivisor};
  check::Bool = true
)
  @assert all(parent(D) === C for D in generators)

  isempty(generators) && return DivisorLattice(generators, C)
  !check && return DivisorLattice(generators, C)

  support_disjoint_union = GeometricPoint[P for D in generators for P in support(D)]
  supp = empty(support_disjoint_union)
  for x in support_disjoint_union
    !any(y -> y == x, supp) && push!(supp,x)
  end
  
  base_mat = matrix(rational_field(), [[div[P] for P in supp] for div in generators])
  rank(base_mat) != length(generators) && throw(ArgumentError(
    "The supplied divisors are not linearly independent over ZZ"
  ))

  L = DivisorLattice(generators, C)
  L.basis_support = supp
  return L
end

function divisor_lattice(
  C::PuncturedMarkedCurve, 
  generators::Vector{Divisor}
)
  F = function_field(C)
  @assert all(function_field(D) == F for D in generators)

  return divisor_lattice(C, GeometricPointDivisor[C(D) for D in generators])
end

function Base.show(io::IO, L::DivisorLattice)
  r = rank(L)
  if iszero(r)
    println(io, "Zero lattice")
  else
    C = curve(L)
    println(io,"Lattice of rank $(r) spanned by divisors of")
    show(io, C)
  end
end

function divisor_lattice_elem(L::DivisorLattice, M::ZZMatrix)

  num_row,num_col = size(M)
  @assert num_row == 1
  @assert num_col == rank(L)

  v = DivisorLatticeElem()
  v.parent = L
  v.vector_realisation = M
  v.divisor_realisation = nothing
  v.divisor_summands = nothing

  return v
end

function Base.show(io::IO, v::DivisorLatticeElem)
  println(io, "Divisor represented by")
  show(io, coordinates(v))
end

function Base.:(==)(v::DivisorLatticeElem, w::DivisorLatticeElem)
  return parent(v) === parent(w) && coordinates(v) == coordinates(w)
end

function Base.:+(v::DivisorLatticeElem, w::DivisorLatticeElem)
  @assert parent(v) === parent(w)
  result = parent(v)(v.vector_realisation + w.vector_realisation)

  Dv = if !isnothing(v.divisor_realisation)
    [(v.divisor_realisation, 1)]
  else
    v.divisor_summands
  end

  Dw = if !isnothing(w.divisor_realisation)
    [(w.divisor_realisation, 1)]
  else
    w.divisor_summands
  end

  if !isnothing(Dv) && !isnothing(Dw)
    result.divisor_summands = vcat(Dv,Dw)
  end

  return result
end

function Base.:*(a::Int, v::DivisorLatticeElem)
  result = parent(v)(ZZ(a) * v.vector_realisation)

  Dv = if !isnothing(v.divisor_realisation)
    [(v.divisor_realisation, a)]
  elseif !isnothing(v.divisor_summands)
    [(D,a * b) for (D,b) in v.divisor_summands]
  else
    nothing
  end

  if !isnothing(Dv)
    result.divisor_summands = Dv
  end

  return result
end

Base.:*(v::DivisorLatticeElem, a::Int) = a * v
Base.:-(v::DivisorLatticeElem) = (-1) * v
Base.:-(v::DivisorLatticeElem, w::DivisorLatticeElem) = v + (-w)

(L::DivisorLattice)(v::Vector{ZZRingElem}) = L(matrix(ZZ, 1, length(v), v))
(L::DivisorLattice)(v::Vector{Int64}) = L(ZZ.(v))
(L::DivisorLattice)(v::ZZMatrix) = divisor_lattice_elem(L,v)
(L::DivisorLattice)(v::Vararg{Integer}) = L(ZZRingElem[a for a in v])

function sublattice(L::DivisorLattice, generators::Vector{DivisorLatticeElem})
  @assert all(parent(v) === L for v in generators)

  n = rank(L)

  if isempty(generators)
    K = divisor_lattice(curve(L), GeometricPointDivisor[])
    return K, hom(K,L,zero_matrix(ZZ,0,rank(L)))
  end
  
  A = reduce(vcat, [coordinates(v) for v in generators])
  H = hnf(A)
  r = Hecke.rank(H)
  B = H[1:r, :]
  min_gen_set = [L(B[j:j, :]) for j in 1:r]

  K = divisor_lattice(curve(L), GeometricPointDivisor[Hecke.divisor(v) for v in min_gen_set])
  i = hom(K,L,B)

  return K,i

end


function Hecke.divisor(v::DivisorLatticeElem)
  if !isnothing(v.divisor_realisation)
    return v.divisor_realisation
  end

  if !isnothing(v.divisor_summands)
    zero = trivial_divisor(curve(v))
    result = sum(Int(a) * D for (D,a) in v.divisor_summands; init = zero)
  else
    zero = trivial_divisor(curve(v))
    coeffs = first(eachrow(v.vector_realisation))
    divs = basis(parent(v))
    result = sum(Int(a) * D for (a,D) in zip(coeffs, divs); init = zero)
  end

  v.divisor_realisation = result
  v.divisor_summands = nothing
  return Hecke.divisor(v)
end

function basis_support(L::DivisorLattice)

  !isnothing(L.basis_support) && return L.basis_support

  points = GeometricPoint[
    P for e in basis(L) for P in support(e)
  ]

  lattice_basis_support = GeometricPoint[]
  for P in points
    any(Q -> P == Q, lattice_basis_support) || 
    push!(lattice_basis_support, P)
  end

  L.basis_support = lattice_basis_support
  return lattice_basis_support
end

function Hecke.reduce(L::DivisorLattice, D::GeometricPointDivisor)
  supp = support(D)

  lattice_basis_support = basis_support(L)
  
  all(any(Q -> Q == P, lattice_basis_support) for P in supp) ||
  throw(ArgumentError("That divisor does not belong to this lattice"))

  M = matrix(ZZ, [[e[P] for P in lattice_basis_support] for e in basis(L)])
  v = matrix(ZZ, [[D[P] for P in lattice_basis_support]])

  b = solve(M, v; side=:left)

  return L(b)
end

function vector_basis(L::DivisorLattice)
  r = rank(L)
  vecs = [matrix(ZZ, 1, r, (i->ZZ(i==j)).([k for k in (1:r)])) for j in (1:r)]
  return DivisorLatticeElem[L(v) for v in vecs]
end

(L::DivisorLattice)(D::GeometricPointDivisor) = reduce(L, D)

curve(L::DivisorLattice) = L.curve
curve(v::DivisorLatticeElem) = curve(parent(v))
Hecke.coordinates(v::DivisorLatticeElem) = v.vector_realisation
Hecke.rank(L::DivisorLattice) = length(L.divisor_basis)
Hecke.basis(L::DivisorLattice) = L.divisor_basis
Base.zero(L::DivisorLattice) = L(ZZRingElem[0 for _ in 1:rank(L)])
Base.zero(v::DivisorLatticeElem) = zero(parent(v))
Base.iszero(v::DivisorLatticeElem) = iszero(coordinates(v))
Base.iszero(L::DivisorLattice) = iszero(rank(L))
Hecke.parent(v::DivisorLatticeElem) = v.parent
Hecke.function_field(L::DivisorLattice) = function_field(curve(L))
Hecke.function_field(v::DivisorLatticeElem) = function_field(parent(v))