#Matrices act on row vectors (so from the left)

##############
#Constructors#
##############

function Hecke.hom(L1::AbstractLattice, L2::AbstractLattice, A::ZZMatrix)
  f = LatticeHom{typeof(L1), typeof(L2)}()
  dims = size(A)
  r1,r2 = rank(L1), rank(L2)
  
  @assert r1 == dims[1]
  @assert r2 == dims[2]

  f.domain = L1
  f.codomain = L2
  A1 = Hecke.free_abelian_group(rank(L1))
  A2 = Hecke.free_abelian_group(rank(L2))
  f.group_hom = Hecke.hom(A1, A2, deepcopy(A))
  
  return f 
end

function Hecke.hom(L1::AbstractLattice, L2::AbstractLattice, A::Vector{Vector{Int}})

  n, m = rank(L1), rank(L2)

  @assert length(A) == n
  @assert all(length(row) == m for row in A)

  entries = Int[a for row in A for a in row]
  return hom(L1, L2, matrix(ZZ, n, m, entries))
end

function induced_map(
  L1::DivisorLattice, 
  L2::DivisorLattice, 
  CC::IrreducibleCorrespondence; 
  check::Bool = true
)
  f1,f2 = functions(CC)
  @assert domain(CC) === curve(L1)
  @assert codomain(CC) === curve(L2)
  if check 
    supp1 = basis_support(L1)
    transform = f2(preimage(f1,supp1))
    supp2 = basis_support(L2)
    all(P -> any(Q -> Q == P, supp2), transform) || 
    throw(ArgumentError("This correspondence does not induce a map on these lattices"))
  end

  A = ZZMatrix(0,rank(L2))
  A = vcat(A, [coordinates(L2(CC(D))) for D in basis(L1)]...)

  return hom(L1,L2,A)
end

function induced_map(
  L1::DivisorLattice, 
  L2::DivisorLattice, 
  CC::Correspondence; 
  check::Bool = true
)
  @assert curve(L1) === domain(CC)
  @assert curve(L2) === codomain(CC)

  return sum(n * induced_map(
    L1, L2, C; check = check
  ) for (n,C) in factor(CC); init = zero_map(L1,L2))
end

function zero_map(L1::AbstractLattice, L2::AbstractLattice)
  Z = zero_matrix(ZZ, rank(L1), rank(L2))
  return hom(L1,L2,Z)
end
######################################################################

function Base.show(io::IO, f::LatticeHom)
  println(io,"Morphism of lattices from")
  show(io,domain(f))
  println(io)
  println(io,"to")
  println(io,codomain(f))
  println(io)
  println(io,"Represented by matrix:")
  show(io, MIME"text/plain"(), matrix(f))
end

function Hecke.identity(L::AbstractLattice)
  return hom(L,L,identity_matrix(ZZ, rank(L)))
end

function Base.:*(a::Int, f::LatticeHom)
  A = matrix(f)
  return hom(domain(f), codomain(f), a * A)
end

Base.:*(f::LatticeHom, a::Int) = a * f
Base.:-(f::LatticeHom) = (-1) * f

function Base.:(==)(f::LatticeHom, g::LatticeHom)
  return (
    codomain(f) === codomain(g) &&
    domain(f) === domain(g) &&
    matrix(f) == matrix(g)
  )
end

function Base.:+(f1::LatticeHom, f2::LatticeHom)
  @assert domain(f1) === domain(f2)
  @assert codomain(f1) === codomain(f2)
  return hom(domain(f1), codomain(f2), matrix(f1) + matrix(f2))
end


function Base.:*(f::LatticeHom, g::LatticeHom)
  @assert codomain(f) === domain(g)
  return hom(domain(f), codomain(g), matrix(f) * matrix(g))
end

function (f::LatticeHom)(v::AbstractLatticeElem)
  @assert f.domain === parent(v)
  A = matrix(f)
  return f.codomain(coordinates(v) * A)
end

is_injective(f::LatticeHom) = Hecke.is_injective(f.group_hom)
is_surjective(f::LatticeHom) = Hecke.is_surjective(f.group_hom)
is_bijective(f::LatticeHom) = Hecke.is_bijective(f.group_hom)

Base.iszero(f::LatticeHom) = iszero(matrix(f))

function is_identity(f::LatticeHom)
  return matrix(f) == identity(domain(f))
end

function Hecke.matrix(f::LatticeHom)
  return f.group_hom.map
end

function Hecke.domain(f::LatticeHom)
  return f.domain
end

function Hecke.codomain(f::LatticeHom)
  return f.codomain
end