##########################
#      Constructors      #
##########################

function geometric_point_divisor(
  C::PuncturedMarkedCurve,
  support_and_coeff::Vector{Tuple{<:Int,GeometricPoint}}
)
  supp = GeometricPoint[P for (_,P) in support_and_coeff]
  @assert all(parent(P) === C for P in supp)

  data = Tuple{Int, GeometricPoint}[]
  checked = GeometricPoint[]
  for P in supp
    any(Q -> P == Q, checked) && continue
    coeff = sum(n for (n,Q) in support_and_coeff if Q == P)
    push!(data, (coeff,P))
    push!(checked, P)
  end

  data = Tuple{Int, GeometricPoint}[
    (n,P) for (n,P) in data if !iszero(n)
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
  print(io, "$(m) * ($(c[1]) : $(c[2]) : $(c[3]))")
end

########################################
#            Moving away               #
########################################

function move_away_with_data(
  D::GeometricPointDivisor,
  S1::Vector{GeometricPoint},
  S2::Vector{GeometricPoint}
)
  #Here S1 is a subset of S2 and the support of D is
  #disjoint from S1
  #this function moves D away from S2 in its S1-equivalence class
  #this means that we find rational function f which defined and  
  #nonzero when restricted to S1 
  #this is Lemma 6.4.34 of [SOW]

  C = parent(D)
  @assert all(parent(P) === C for P in S1)
  @assert all(parent(P) === C for P in S2)
  @assert all_distinct(S1)
  @assert all_distinct(S2)

  Z = trivial_divisor(C)

  S1div = sum(S1; init = Z)
  S2div = sum(S2; init = Z)

  all(P -> P in S2div, S1) || 
  throw(ArgumentError("S1 must be a subset of S2"))

  any(P -> P in D, S1) && 
  throw(ArgumentError("The input set is not disjoint with D"))

  S2_part_of_D = sum(n * P for (n,P) in factor(D) if P in S2div; init=Z)

  if iszero(S2_part_of_D)
    return D,one(function_field(C))
  end
  if iszero(degree(S2_part_of_D))
    bool_val,h = is_principal_with_data(S2_part_of_D)
    bool_val && return D - S2_part_of_D, inv(h)
  end

  fixed_part_of_D = D - S2_part_of_D

  Dplus = zero_divisor(S2_part_of_D)
  Dminus = pole_divisor(S2_part_of_D)

  Dminus_eps = Dminus + sum(support(Dminus); init = Z)
  Stilde = sum(
    GeometricPoint[P for P in S2 if !(P in D || P in S1div)];
    init = Z
  )
  E = Dminus_eps + Stilde + S1div

  p = find_point(C, S2div)
  n = max(1, 2*genus(C) - 1 + degree(E)) # = max(1, deg KC + degree(E) + 1)
  
  np_plus_D = n * p + S2_part_of_D
  Ifin, Iinf = ideals(np_plus_D)
  Jfin, Jinf = inv(Ifin), inv(Iinf)

  ids = [place(Q) * (is_infinite(Q) ? Jinf : Jfin) for Q in S2]

  candidate_space = riemann_roch_space(np_plus_D)

  for c in (1:30)
    f = sum(c^r * b for (r,b) in enumerate(candidate_space))
    if all(!(f in qI) for qI in ids)
      @show f
      return D + C(divisor(f)), f
    end
  end
end

function move_away(
  D::GeometricPointDivisor,
  S1::Vector{GeometricPoint},
  S2::Vector{GeometricPoint}
)
  return move_away_with_data(D,S1,S2)[1]
end


function find_point(C::PuncturedMarkedCurve, Sdiv::GeometricPointDivisor; width::Int = 10)
  @assert parent(Sdiv) === C

  width > 0 || throw(ArgumentError("width must be positive")) 

  points = infinite_points(C)
  filter!(P-> !(P in Sdiv) && is_smooth(P), points)
  degrees = (degree_over_QQ).(points)

  i = findfirst(isone, degrees)
  !isnothing(i) && return points[i]

  for it in (0 : width)
    itbar = QQBar(it)
    for x in (iszero(itbar) ? QQBarFieldElem[itbar] : QQBarFieldElem[itbar, -itbar])
      fib_x = finite_fiber(C,x)
      filter!(P -> !(P in Sdiv) && is_smooth(P), fib_x)
      isempty(fib_x) && continue
      @show fib_x
      degs_fib_x = degree_over_QQ.(fib_x)
      i = findfirst(isone, degs_fib_x)
      !isnothing(i) && return fib_x[i]
      append!(points, fib_x)
      append!(degrees, degs_fib_x)
    end
  end

  isempty(points) && return find_point(C,Sdiv; width = 2 * width)

  _,i = findmin(degrees)
  @show points[i]
  return points[i]
end

function Hecke.evaluate(
  f::AbstractAlgebra.Generic.FunctionFieldElem,
  D::GeometricPointDivisor
)
  fac = factor(D)
  return prod(evaluate(f,P)^n for (n,P) in fac; init = one(QQBar))
end

#########################################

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

Hecke.canonical_divisor(C::PuncturedMarkedCurve) = C(canonical_divisor(function_field(C)))

Hecke.pole_divisor(D::GeometricPointDivisor) = zero_divisor(-D)
Hecke.is_effective(D::GeometricPointDivisor) = (zero_divisor(D) == D)

Base.in(P::GeometricPoint, D::GeometricPointDivisor) = P in support(D)
Hecke.parent(P::GeometricPointDivisor) = P.parent
Hecke.function_field(D::GeometricPointDivisor) = function_field(parent(D))
curve(D::GeometricPointDivisor) = parent(D)

############################################
###copying already existing functionality###
Hecke.is_principal(D::GeometricPointDivisor) = is_principal(divisor(D))
Hecke.is_principal_with_data(D::GeometricPointDivisor) = is_principal_with_data(divisor(D))
Hecke.riemann_roch_space(D::GeometricPointDivisor) = riemann_roch_space(divisor(D))
Hecke.dimension(D::GeometricPointDivisor) = dimension(divisor(D))
Hecke.gap_numbers(D::GeometricPointDivisor) = gap_numbers(divisor(D))
Hecke.index_of_speciality(D::GeometricPointDivisor) = index_of_speciality(divisor(D))
Hecke.ideals(D::GeometricPointDivisor) = ideals(divisor(D))
############################################


################
#   Helpers    #
################


#not used currently
function yield_matrix(functions::Vector{<:AbstractAlgebra.Generic.FunctionFieldElem})
  #takes as input function field elements T, outputs a basis B and vector representations v for 
  #every element in T in basis B. Mainly used for completing bases and computing ranks/inverses

  if length(functions) == 0 
    return [], []
  end

  F = parent(functions[1])
  k = constant_field(F)[1]
  x,y = F(gen(base_ring(F))), gen(F)

  Dx = lcm([lcm([denominator(a) for a in coordinates(f)]) for f in functions])
  functions_cleared = [Dx * f for f in functions]
  N = maximum(maximum(degree(numerator(a)) for a in coordinates(f)) for f in functions_cleared) + 1

  vecs = Vector{Vector{elem_type(k)}}()

  for f in functions_cleared
    v = Vector{elem_type(k)}()
    for a in coordinates(f)
      coeff = [k(c) for c in Tuple(Hecke.coefficients(numerator(a)))]
      append!(v, [coeff; fill(zero(k), N - length(coeff))])
    end
    push!(vecs, v)
  end 

  B = [x^i * y^j for j in (0:degree(F) - 1) for i in (0 : N - 1)]

  #so sum(a * b for (a,b) in zip(vecs[i],B[i])) == functions[i] returns true
  return vecs, B

end