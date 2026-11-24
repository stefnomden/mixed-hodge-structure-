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
  @assert all(
    supp[i] != supp[j] 
    for i in eachindex(supp)
    for j in (i+1):lastindex(supp)
  ) "There must be no duplicate correspondences in the defining data"
  data = Tuple{Int, IrreducibleCorrespondence}[(n,C) for (n,C) in data if !iszero(n)]
  return Correspondence(data, domain, codomain)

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

#JacobianHom constructors

function jacobian_hom(J1::Jacobian, J2::Jacobian, CC::Correspondence)
  Phi = JacobianHom(J1,J2)
  Phi.correspondence = CC
  return Phi
end

################################################################

function Base.show(io::IO, CC::IrreducibleCorrespondence)
  println("Irreducible correspondence")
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
  println("Correspondence of degree $(degree(CC)) supported on $(length(factor(CC))) irreducible correspondences")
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


Hecke.degree(CC::Correspondence) = sum((first).(factor(CC)); init = 0)
functions(CC::IrreducibleCorrespondence) = (CC.f1,CC.f2)
Hecke.domain(CC::IrreducibleCorrespondence) = codomain(functions(CC)[1])
Hecke.codomain(CC::IrreducibleCorrespondence) = codomain(functions(CC)[2])
Base.getindex(CC::IrreducibleCorrespondence, i::Int) = [domain(CC.f1),CC.f1,CC.f2][i]
Hecke.support(CC::Correspondence) = IrreducibleCorrespondence[CC for (_,CC) in CC.data]
Hecke.factor(CC::Correspondence) = CC.data
Hecke.domain(CC::Correspondence) = CC.domain
Hecke.codomain(CC::Correspondence) = CC.codomain

##########################################################################################

#rewrite this when GeometricDivisor is fixed
function is_correspondence_of_PMC(CC::IrreducibleCorrespondence)
  C1 = domain(CC)
  C2 = codomain(CC)
  f1,f2 = functions(CC)

  pullpushD2 = f1(preimage(f2, punctures(C2)))
  all(P -> any(Q -> Q==P, punctures(C1)), pullpushD2) || return false
  
  pullpushE1 = f1(preimage(f2, marks(C1)))
  all(P -> any(Q -> Q==P, marks(C2)), pullpushE1) || return false

  return true
end

function divisor_action(CC::IrreducibleCorrespondence, D::Divisor)
  f1,f2 = functions(CC)
  return divisor_pushforward(f2,divisor_pullback(f1,D))
end

(CC::IrreducibleCorrespondence)(D::Divisor) = divisor_action(CC,D)

function divisor_action(CC::Correspondence, D::Divisor)
  Z = trivial_divisor(function_field(codomain(CC)))
  return sum(n * C(D) for (n,C) in factor(CC); init = Z)
end

(CC::Correspondence)(D::Divisor) = divisor_action(CC,D)