################################
#        CONSTRUCTORS          #
################################

function irreducible_correspondence(f1::PuncturedMarkedCurveMorphism, f2::PuncturedMarkedCurveMorphism)
  @assert domain(f1) === domain(f2)
  return IrreducibleCorrespondence(f1,f2)
end

function correspondence(
  data::Vector{Tuple{Int, IrreducibleCorrespondence}},
  domain::PuncturedMarkedCurve,
  codomain::PuncturedMarkedCurve
)
  supp = IrreducibleCorrespondence[C for (_,C) in data]

  @assert all(Hecke.domain(C) === domain for C in supp)
  @assert all(Hecke.codomain(C) === codomain for C in supp)
  
  output = Tuple{Int, IrreducibleCorrespondence}[]
  checked = IrreducibleCorrespondence[]
  for C in supp
    any(D -> C == D, checked) && continue
    coeff = sum(n for (n,D) in data if D == C)
    push!(output, (coeff,C))
    push!(checked, C)
  end

  output = Tuple{Int, IrreducibleCorrespondence}[
    (n,C) for (n,C) in output if !iszero(n)
  ]
  return Correspondence(output, domain, codomain)

end

all_distinct(points::Vector{GeometricPoint}) = all(
  points[i] != points[j] 
  for i in eachindex(points)
  for j in (i+1):lastindex(points)
)

function correspondence(CC::IrreducibleCorrespondence)
  f1,f2 = functions(CC)
  return correspondence(
    Tuple{Int,IrreducibleCorrespondence}[(1,CC)], codomain(f1), codomain(f2)
  )
end

function Base.:+(CC1::Correspondence, CC2::Correspondence)
  @assert domain(CC1) === domain(CC2)
  @assert codomain(CC1) === codomain(CC2)

  result = copy(factor(CC1))

  for (n,C) in factor(CC2)
    i = findfirst(a -> a[2] == C, result)
    if isnothing(i)
      push!(result, (n,C))
    else
      m, existing_C = result[i]
      result[i] = (n + m, existing_C)
    end
  end

  result = Tuple{Int,IrreducibleCorrespondence}[A for A in result if !iszero(A[1])]

  return correspondence(result, domain(CC1), codomain(CC1))
end

Base.:+(CC1::Correspondence, CC2::IrreducibleCorrespondence) = CC1 + correspondence(CC2)
Base.:+(CC1::IrreducibleCorrespondence, CC2::Correspondence) = CC2 + CC1
Base.:+(CC1::IrreducibleCorrespondence, CC2::IrreducibleCorrespondence) = correspondence(CC1) + CC2

function Base.:-(CC::Correspondence)
  return correspondence(
    Tuple{Int,IrreducibleCorrespondence}[(-n,C) for (n,C) in factor(CC)],
    domain(CC),
    codomain(CC)
  )
end

Base.:-(CC::IrreducibleCorrespondence) = -correspondence(CC)

Base.:-(CC1::Union{Correspondence, IrreducibleCorrespondence},
CC2::Union{Correspondence, IrreducibleCorrespondence}
) = CC1 + (-CC2)

function Base.:*(n::Int, CC::Correspondence)
  iszero(n) && return trivial_correspondence(domain(CC), codomain(CC))
  return correspondence(
    Tuple{Int,IrreducibleCorrespondence}[(n * m, C) for (m,C) in factor(CC)],
    domain(CC),
    codomain(CC)
  )
end

Base.:*(n::Int, CC::IrreducibleCorrespondence) = n * correspondence(CC)
Base.:*(
  CC::Union{Correspondence, IrreducibleCorrespondence}, 
  n::Int
) = n * CC

trivial_correspondence(C1::PuncturedMarkedCurve, C2::PuncturedMarkedCurve) = correspondence(
  Tuple{Int,IrreducibleCorrespondence}[], C1, C2
)

############################
#JacobianHom constructor(s)#
############################

#add a function that just takes a correspondence when jacobians are properly cached

function jacobian_hom(J1::Jacobian, J2::Jacobian, CC::Correspondence)
  @assert curve(J1) === domain(CC)
  @assert curve(J2) === codomain(CC)
  Phi = JacobianHom(J1,J2)
  Phi.correspondence = CC
  return Phi
end

function jacobian_hom(J1::Jacobian, J2::Jacobian, CC::IrreducibleCorrespondence)
  return jacobian_hom(J1,J2,correspondence(CC))
end

function Hecke.dual(Phi::JacobianHom)
  CC = correspondence(Phi)
  return jacobian_hom(codomain(Phi), domain(Phi), transpose(CC))
end

function Hecke.identity(J::Jacobian)
  id = identity(curve(J))
  return jacobian_hom(J,J,irreducible_correspondence(id,id))
end

Base.zero(J1::Jacobian, J2::Jacobian) = jacobian_hom(
  J1,J2,trivial_correspondence(J1, J2)
)

################################################################

function Base.show(io::IO, CC::IrreducibleCorrespondence)
  println(io, "Irreducible correspondence")
end

function Base.show(io::IO, ::MIME"text/plain", CC::IrreducibleCorrespondence)
  f1, f2 = functions(CC)

  println(io, "Irreducible correspondence")
  println(io)
  println(io, "          C")
  println(io, "     f₁ ↙   ↘ f₂")
  println(io, "       C₁   C₂")
  println(io)

  curves = (
    ("C", domain(f1)),
    ("C₁", codomain(f1)),
    ("C₂", codomain(f2))
  )

  for (label, curve) in curves
    print(io, "  ", rpad(label, 2), ": ")
    show(io, plane_equation(curve))
    println(io, " = 0")
  end

  println(io)
  print(io, "  f₁ coordinate images: ")
  show(io, images(f1))
  println(io)
  print(io, "  f₂ coordinate images: ")
  show(io, images(f2))

  return nothing
end

function Base.show(io::IO, CC::Correspondence)
  println(io, "Correspondence of degree $(degree(CC)) supported on $(length(factor(CC))) irreducible correspondences")
end

function Base.show(io::IO, Phi::JacobianHom)
  println(io, "Morphism of Jacobians")
  show(io, MIME"text/plain"(), correspondence(Phi))
end

################################################################

Base.iszero(CC::Correspondence) = isempty(factor(CC))

function Base.getindex(CC::Correspondence, C::IrreducibleCorrespondence)
  i = findfirst(a->a==C,support(CC))
  isnothing(i) && return Int(0)
  return factor(CC)[i][1]
end

function Base.:(==)(CC1::IrreducibleCorrespondence, CC2::IrreducibleCorrespondence)
  return functions(CC1) == functions(CC2)
end

function Base.:(==)(CC1::Correspondence, CC2::Correspondence)
  domain(CC1) === domain(CC2) || return false
  codomain(CC1) === codomain(CC2) || return false
  fac1 = factor(CC1)
  fac2 = factor(CC2)
  return all(A in fac2 for A in fac1) && all(A in fac1 for A in fac2) 
end

function Base.in(C::IrreducibleCorrespondence, CC::Correspondence)
  return C in support(CC)
end

function Hecke.transpose(CC::IrreducibleCorrespondence)
  f1,f2 = functions(CC)
  return irreducible_correspondence(f2,f1)
end

function Hecke.transpose(CC::Correspondence)
  data = factor(CC)
  C1 = domain(CC)
  C2 = codomain(CC)
  return correspondence(
    Tuple{Int,IrreducibleCorrespondence}[(n,transpose(C)) for (n,C) in data],
    C2,C1
  )
end

function Hecke.degree(CC::IrreducibleCorrespondence)
  f1,f2 = functions(CC)
  return (degree(f1), degree(f2))
end


function Hecke.degree(CC::Correspondence)
  fac = factor(CC)
  degs = Tuple{Int,Int}[degree(C) for (_,C) in fac]
  return (
    sum(n * degs[i][1] for (i,(n,_)) in enumerate(fac); init = 0),
    sum(n * degs[i][2] for (i,(n,_)) in enumerate(fac); init = 0)
  )

end

functions(CC::IrreducibleCorrespondence) = (CC.f1,CC.f2)
Hecke.domain(CC::IrreducibleCorrespondence) = codomain(functions(CC)[1])
Hecke.codomain(CC::IrreducibleCorrespondence) = codomain(functions(CC)[2])
Base.getindex(CC::IrreducibleCorrespondence, i::Int) = [domain(CC.f1),CC.f1,CC.f2][i]
Hecke.support(CC::Correspondence) = IrreducibleCorrespondence[CC for (_,CC) in CC.data]
Hecke.factor(CC::Correspondence) = CC.data
Hecke.domain(CC::Correspondence) = CC.domain
Hecke.codomain(CC::Correspondence) = CC.codomain

##########################################################################################


function is_correspondence_of_PMC(CC::IrreducibleCorrespondence)
  return (
    is_correspondence_of_MC(CC) && 
    is_correspondence_of_PC(CC)
  )
end

function is_correspondence_of_MC(CC::IrreducibleCorrespondence)
  C1 = domain(CC)
  C2 = codomain(CC)
  f1,f2 = functions(CC)

  pullpushE1 = f2(preimage(f1, marks(C1)))
  all(P -> any(Q -> Q==P, marks(C2)), pullpushE1) || return false

  return true
end

function is_correspondence_of_PC(CC::IrreducibleCorrespondence)
  C1 = domain(CC)
  C2 = codomain(CC)
  f1,f2 = functions(CC)

  pullpushD2 = f1(preimage(f2, punctures(C2)))
  all(P -> any(Q -> Q==P, punctures(C1)), pullpushD2) || return false

  return true
end

is_correspondence_of_PC(CC::Correspondence) = all(
  is_correspondence_of_PC(C) for C in support(CC)
  )
is_correspondence_of_MC(CC::Correspondence) = all(
  is_correspondence_of_MC(C) for C in support(CC)
  )
is_correspondence_of_PMC(CC::Correspondence) = all(
  is_correspondence_of_PMC(C) for C in support(CC)
  )

function divisor_action(
  CC::IrreducibleCorrespondence, 
  D::Union{Divisor, GeometricPointDivisor}
)
  if D isa Divisor
    @assert function_field(D) === function_field(domain(CC))
  else
    @assert curve(D) === domain(CC)
  end
  f1,f2 = functions(CC)
  return divisor_pushforward(f2,divisor_pullback(f1,D))
end

(CC::IrreducibleCorrespondence)(D::Union{Divisor, GeometricPointDivisor}) = divisor_action(CC,D)

function divisor_action(
  CC::Correspondence, 
  D::Union{Divisor, GeometricPointDivisor}
)

  Z = if D isa Divisor
    @assert function_field(D) === function_field(domain(CC))
    trivial_divisor(function_field(codomain(CC)))
  else
    @assert domain(CC) === curve(D)
    trivial_divisor(codomain(CC))
  end

  return sum(n * C(D) for (n,C) in factor(CC); init = Z)
end

(CC::Correspondence)(D::Union{Divisor, GeometricPointDivisor}) = divisor_action(CC,D)

################################################################################

function Base.:(==)(Phi1::JacobianHom, Phi2::JacobianHom)
  domain(Phi1) === domain(Phi2) || return false
  codomain(Phi1) === codomain(Phi2) || return false
  correspondence(Phi1) == correspondence(Phi2) && return true
  throw(ErrorException("The underlying correspondences are not equal,
  this does not imply the induced morphisms are not equal."))
end

Base.:*(n::Int, Phi::JacobianHom) = jacobian_hom(
  domain(Phi),codomain(Phi), n * correspondence(Phi)
)
Base.:*(Phi::JacobianHom, n::Int) = n * Phi
Base.:-(Phi::JacobianHom) = (-1) * Phi

function Base.:+(Phi1::JacobianHom, Phi2::JacobianHom)
  @assert domain(Phi1) === domain(Phi2)
  @assert codomain(Phi1) === codomain(Phi2)
  return jacobian_hom(
    domain(Phi1),
    codomain(Phi1),
    correspondence(Phi1) + correspondence(Phi2)
  )
end

Base.:-(Phi1::JacobianHom, Phi2::JacobianHom) = Phi1 + (-Phi2)

function action_on_points(Phi::JacobianHom, P::JacobianPoint)
  @assert domain(Phi) === parent(P)
  CC = correspondence(Phi)
  return codomain(Phi)(CC(divisor(P)))
end

(Phi::JacobianHom)(P::JacobianPoint) = action_on_points(Phi,P)

Hecke.domain(Phi::JacobianHom) = Phi.domain
Hecke.codomain(Phi::JacobianHom) = Phi.codomain
correspondence(Phi::JacobianHom) = Phi.correspondence