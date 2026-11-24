##########################
#      Constructors      #
##########################

function geometric_point_divisor(
  C::PuncturedMarkedCurve,
  support_and_coeff::Vector{Tuple{<:Int,GeometricPoint}}
)
  supp = GeometricPoint[P for (_,P) in support_and_coeff]
  @assert all(parent(P) === C for P in supp)
  @assert all(
    supp[i] != supp[j] 
    for i in eachindex(supp)
    for j in (i+1):lastindex(supp)
  ) "There must be no duplicate correspondences in the defining data"

  data = Tuple{Int, GeometricPoint}[
    (n,P) for (n,P) in support_and_coeff if !iszero(n)
  ]

  D = GeometricPointDivisor(C)
  D.support_and_coeff = data
  return D
end

function geometric_point_divisor(
  C::PuncturedMarkedCurve,
  D::Divisor
)
  @assert function_field(D) === function_field(C)
  output = GeometricPointDivisor(C)
  output.ideal_divisor = D
  return output
end

(C::PuncturedMarkedCurve)(D::Divisor) = geometric_point_divisor(C, D)

function geometric_divisor(P::GeometricPoint)
  D = GeometricPointDivisor(parent(P))
  D.support_and_coeff = Tuple{Int,GeometricPoint}[(1,P)]
  if !isnothing(P.place)
    D.ideal_divisor = divisor(P)
  end
  return D
end 

function Base.:+(D1::GeometricPointDivisor, D2::GeometricPointDivisor)
  @assert parent(D1) === parent(D2)

  output = GeometricPointDivisor(parent(D1))

  if !isnothing(D1.support_and_coeff) && !isnothing(D2.support_and_coeff)
    result = copy(factor(D1))

    for (n,Q) in factor(D2)
      i = findfirst(a -> a[2] == Q, result)
      if isnothing(i)
        push!(result, (n,Q))
      else
        m, existing_Q = result[i]
        result[i] = (n + m, existing_Q)
      end
    end

    result = Tuple{Int,GeometricPoint}[A for A in result if !iszero(A[1])]
    output.support_and_coeff = result
  end

  if !isnothing(D1.ideal_divisor) && !isnothing(D2.ideal_divisor)
    output.ideal_divisor = divisor(D1) + divisor(D2)
  end

  if (
    xor(!isnothing(D1.ideal_divisor), !isnothing(D2.ideal_divisor)) &&
    xor(!isnothing(D1.support_and_coeff), !isnothing(D2.support_and_coeff))
  )
    assure_has_ideal_divisor(D1)
    assure_has_ideal_divisor(D2)
    output.ideal_divisor = divisor(D1) + divisor(D2)
  end

  return output
end

Base.:+(D1::GeometricPointDivisor,D2::GeometricPoint) = D1 + geometric_divisor(D2)
Base.:+(D1::GeometricPoint,D2::GeometricPointDivisor) = D2 + D1
Base.:+(D1::GeometricPoint,D2::GeometricPoint) = D2 + geometric_divisor(D1)

function Base.:-(D::GeometricPointDivisor)
  output = GeometricPointDivisor(parent(D))
  if !isnothing(D.ideal_divisor)
    output.ideal_divisor = -divisor(D)
  end

  if !isnothing(D.support_and_coeff) 
    output.support_and_coeff = Tuple{Int,GeometricPoint}[(-n,P) for (n,P) in factor(D)]
  end 
  
  return output

end

Base.:-(P::GeometricPoint) = -geometric_divisor(P)
Base.:-(
  D1::Union{GeometricPoint, GeometricPointDivisor},
  D2::Union{GeometricPoint, GeometricPointDivisor}
) = D1 + (-D2)

function Base.:*(n::Int, D::GeometricPointDivisor)
  iszero(n) && return trivial_divisor(parent(D))

  output = GeometricPointDivisor(parent(D))

  if !isnothing(D.support_and_coeff)
    output.support_and_coeff = Tuple{Int, GeometricPoint}[
    (n * m, P) for (m,P) in factor(D)
    ]
  end

  if !isnothing(D.ideal_divisor)
    output.ideal_divisor = n * divisor(D)
  end

  return output
end

Base.:*(n::Int, P::GeometricPoint) = n * geometric_divisor(P)
Base.:*(
  D::Union{GeometricPoint, GeometricPointDivisor},
  n::Int
) = n * D

function Hecke.trivial_divisor(C::PuncturedMarkedCurve) 
  D = GeometricPointDivisor(C)
  D.ideal_divisor = trivial_divisor(function_field(C))
  D.support_and_coeff = Tuple{Int,GeometricPoint}[]
  return D
end

########################################
function Base.show(io::IO, D::GeometricPointDivisor)
  if iszero(D)
    print(io,"Trivial divisor")
    return
  end
  print(io, "Divisor of points")

end

function Base.show(io::IO, ::MIME"text/plain", D::GeometricPointDivisor)
  if iszero(D)
    print(io, "Trivial divisor")
    return
  end
  if isnothing(D.support_and_coeff)
    println(io, "Divisor represented in ideal representation")
    show(io, divisor(D))
    return
  end

  for (n,P) in factor(D)[1:end-1]
    c = coordinates(P)
    println(io, "$(n) * ($(c[1]) : $(c[2]) : $(c[3])) +")
  end
  m,Q = factor(D)[end]
  c = coordinates(Q)
  print(io, "$(m) * ($(c[1]) : $(c[2]) : $(c[3])).")
end

########################################
function assure_has_support(D::GeometricPointDivisor)
  if !isnothing(D.support_and_coeff)
    return 
  end
  @assert !isnothing(D.ideal_divisor)
  C = parent(D)
  supp = support(divisor(D))
  dat = Tuple{Int,GeometricPoint}[(n,C(p)) for (p,n) in supp]
  D.support_and_coeff = dat
end

function assure_has_ideal_divisor(D::GeometricPointDivisor)
  if !isnothing(D.ideal_divisor)
    return
  end
  @assert !isnothing(D.support_and_coeff)
  D.ideal_divisor = sum(
    n * divisor(P) for (n,P) in D.support_and_coeff;
    init = trivial_divisor(function_field(D))
  )
end

function Hecke.factor(D::GeometricPointDivisor)
  assure_has_support(D)
  return D.support_and_coeff
end

function Hecke.divisor(D::GeometricPointDivisor)
  assure_has_ideal_divisor(D)
  return D.ideal_divisor
end

function Base.iszero(D::GeometricPointDivisor)
  isnothing(D.support_and_coeff) && return iszero(divisor(D))
  return isempty(factor(D))
end

function Hecke.support(D::GeometricPointDivisor)
  assure_has_support(D)
  return GeometricPoint[P for (_,P) in factor(D)]
end

function Base.getindex(D::GeometricPointDivisor, P::GeometricPoint)
  i = findfirst(a -> a == P, support(D))
  isnothing(i) && return Int(0)
  return factor(D)[i][1]
end

function Base.:(==)(D1::GeometricPointDivisor, D2::GeometricPointDivisor)
  parent(D1) === parent(D2) || return false

  if !isnothing(D1.ideal_divisor) && !isnothing(D2.ideal_divisor)
    return divisor(D1) == divisor(D2)
  end

  if !isnothing(D1.support_and_coeff) && !isnothing(D2.support_and_coeff)
    fac1 = factor(D1)
    fac2 = factor(D2)
    return all(A in fac2 for A in fac1) && all(A in fac1 for A in fac2)
  end

  return divisor(D1) == divisor(D2)
end

function Hecke.zero_divisor(D::GeometricPointDivisor)

  output = GeometricPointDivisor(parent(D))

  if !isnothing(D.support_and_coeff)
    output.support_and_coeff = Tuple{Int,GeometricPoint}[
      A for A in factor(D) if A[1] > 0 
    ]
  end

  if !isnothing(D.ideal_divisor)
    output.ideal_divisor = zero_divisor(divisor(D))
  end

  return output
end

function Hecke.degree(D::GeometricPointDivisor)

  if !isnothing(D.support_and_coeff)
    return sum(n for (n,_) in factor(D); init = 0)
  end

  return degree(divisor(D))
end

Hecke.pole_divisor(D::GeometricPointDivisor) = zero_divisor(-D)
Hecke.is_effective(D::GeometricPointDivisor) = (zero_divisor(D) == D)

Base.in(P::GeometricPoint, D::GeometricPointDivisor) = P in support(D)
Hecke.parent(P::GeometricPointDivisor) = P.parent
Hecke.function_field(D::GeometricPointDivisor) = function_field(parent(D))

############################################
###copying already existing functionality###
Hecke.is_principal(D::GeometricPointDivisor) = is_principal(divisor(D))
Hecke.is_principal_with_data(D::GeometricPointDivisor) = is_principal_with_data(divisor(D))
Hecke.riemann_roch_space(D::GeometricPointDivisor) = riemann_roch_space(divisor(D))
Hecke.dimension(D::GeometricPointDivisor) = dimension(divisor(D))
Hecke.gap_numbers(D::GeometricPointDivisor) = gap_numbers(divisor(D))
Hecke.index_of_speciality(D::GeometricPointDivisor) = index_of_speciality(divisor(D))
############################################
