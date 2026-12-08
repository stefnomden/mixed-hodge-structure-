function punctured_marked_curve_morphism(
  C1::PuncturedMarkedCurve, 
  C2::PuncturedMarkedCurve, 
  images::NTuple{2,AbstractAlgebra.Generic.FunctionFieldElem};
  check = true
  )
  a,b = images
  @assert parent(a) === function_field(C1)
  @assert parent(b) === function_field(C1)

  if check
    @assert iszero(plane_equation(C2)(a,b))
    @assert !(is_constant_image(a) && is_constant_image(b))
  end

  return PuncturedMarkedCurveMorphism(C1,C2,images,nothing)

end

function is_constant_image(h)
  c = coeff(h, 0)
  F = parent(h)
  return Hecke.is_constant(c) && h == F(c)
end

const PMCM = PuncturedMarkedCurveMorphism

function Base.show(io::IO, phi::PMCM)
  println(io,"Morphism of curves")
end

function(phi::PMCM)(h::AbstractAlgebra.Generic.FunctionFieldElem)
  @assert function_field(codomain(phi)) === parent(h)
  f,g = images(phi)
  F = function_field(domain(phi))
  im_den = denominator(h)(f)
  num = numerator(h)
  im_num = sum(
    coeff(num,i)(f) * g^i for i in (0:degree(num)); init = zero(F)
  )
  return F(im_num) // F(im_den)
end

#############
# preimages #
#############

function divisor_pullback(phi::PMCM, D::GeometricPointDivisor)
  @assert parent(D) === codomain(phi)
  phi_ast_D = divisor_pullback(phi, divisor(D))
  return geometric_point_divisor(domain(phi), phi_ast_D)
end

function divisor_pullback(phi::PMCM, D::Divisor)
  #computes the divisor phi^* D for a divisor D on codomain(phi)
  #returns the divisor phi^ast D on domain(phi)
  Dplus = zero_divisor(D)
  Dmin  = pole_divisor(D)

  return (
    effective_divisor_pullback(phi,Dplus;check=false) - 
    effective_divisor_pullback(phi,Dmin;check=false)
  )
end

function effective_divisor_pullback(phi::PMCM, D::Divisor; check = true)
  if check
    @assert is_effective(D)
  end

  @assert function_field(codomain(phi)) === function_field(D)

  Ifin, Iinf = ideals(D)

  kC1 = function_field(domain(phi))
  kC2 = function_field(codomain(phi))

  Oinf = infinite_maximal_order(kC1)
  Ofin = finite_maximal_order(kC1)
  x = kC2(gen(base_ring(kC2)))

  h_fin = minimum(numerator(Ifin))(x)
  h_inf = 1//x^valuation(minimum(numerator(Iinf)))

  Hfin = phi(h_fin)
  Hinf = phi(h_inf)
  Bfin = [phi(g) for g in basis(Ifin)]
  Binf = [phi(g) for g in basis(Iinf)]

  frac_id_maker(O,B,H) = sum(b * O for b in B; init = H * O)

  E_fin = zero_divisor(divisor(frac_id_maker(Ofin,Bfin,Hfin), frac_id_maker(Oinf,Bfin,Hfin)))
  E_inf = zero_divisor(divisor(frac_id_maker(Ofin,Binf,Hinf), frac_id_maker(Oinf,Binf,Hinf)))

  return E_fin + E_inf

end

function point_preimage_to_divisor(phi::PMCM, Q::GeometricPoint)
  #computes phi^{-1}(Q) scheme-theoretically
  #returns a divisor on domain(phi)
  @assert codomain(phi) === parent(Q)
  return effective_divisor_pullback(phi,divisor(Q); check=false)
end

function preimage(phi::PMCM, pts::Vector{GeometricPoint})
  C2 = codomain(phi)
  C1 = domain(phi)
  @assert all(parent(Q) === C2 for Q in pts)
  isempty(pts) && return GeometricPoint[]
  D = sum(divisor(Q) for Q in pts)
  return GeometricPoint[C1(Q) for (Q,_) in support(divisor_pullback(phi, D))]
end

function preimage(phi::PMCM, Q::GeometricPoint)
  return preimage(phi, GeometricPoint[Q])
end

#TODO: add action on jacobian. this requires jacobian for curves (not hard but has to be done)

##########
# images #
##########

function(phi::PMCM)(points::Vector{GeometricPoint})
  return GeometricPoint[phi(P) for P in points]
end

function(phi::PMCM)(P::GeometricPoint)
  @assert domain(phi) === parent(P)

  f,g = images(phi)

  if is_affine(P)
    try 
      return handle_coordinate_image(phi,P,[evaluate(f,P), evaluate(g,P), one(QQBar)])
    catch 
    end
  end
  return evaluate_exception(phi,P)
end

function evaluate_exception(phi::PMCM, P::GeometricPoint)
  #here we are in the case where evaluating P at f and g 
  #produces an error (so there is a pole there or something like that)
  #or the point P is at infinity.
  coords = coordinates(phi)
  f,g = images(phi)
  p = coordinates(P)

  ev = [F(p...) for F in coords]

  !all((iszero).(ev)) && return handle_coordinate_image(phi,P,ev)

  Ptilde = place(P)
  O = order(Ptilde)
  spec_val(f,P) = iszero(f) ? 1 : valuation(f * O, P)
  valuations = [spec_val(f, Ptilde), spec_val(g, Ptilde), 0]
  i = argmin(valuations)
  h = [f,g,one(function_field(P))][i]

  return handle_coordinate_image(phi,P,[evaluate(f//h,P), evaluate(g//h,P), evaluate(1//h,P)])

end

function handle_coordinate_image(phi::PMCM, P::GeometricPoint, Q::Vector{QQBarFieldElem})
  places = places_above(codomain(phi), Q)
  F = function_field(codomain(phi))
  length(places) == 1 && return only(places)

  for R in places
    r = place(R)
    all(iszero(evaluate(phi(F(b)), P)) for b in basis(r)) && return R
  end
  error("Something went wrong; this is a bug")
end

function divisor_pushforward(phi::PMCM, D::GeometricPointDivisor)
  @assert parent(D) === domain(phi)
  data = factor(D)
  Z = trivial_divisor(codomain(phi))
  return sum(n * phi(P) for (n,P) in data; init = Z)
end

function divisor_pushforward(phi::PMCM, D::Divisor)
  @assert function_field(domain(phi)) === function_field(D)
  C1 = domain(phi)
  #support can be quite expensive
  supp = support(D)

  ims = [(phi(C1(P)),nP) for (P,nP) in supp]

  return sum(n * divisor(Q) for (Q,n) in ims; init = trivial_divisor(function_field(codomain(phi))))
end

(phi::PMCM)(D::Divisor) = divisor_pushforward(phi,D)
(phi::PMCM)(D::GeometricPointDivisor) = divisor_pushforward(phi,D)

function (phi::PMCM)(points_and_mulp::Vector{Tuple{GeometricPoint, Int}})
  C1 = domain(phi)
  @assert all(parent(P) === C1 for P in (first).(points_and_mulp))
  
  return phi(geometric_point_divisor(C1,
    Tuple{Int, GeometricPoint}[(n,P) for (P,n) in points_and_mulp]
  ))
end

##################
# misc functions #
##################

function Hecke.identity(C::PuncturedMarkedCurve)
  F = function_field(C)
  x,y = F(gen(base_ring(F))), gen(F)
  return punctured_marked_curve_morphism(C, C, (x,y); check=false)
end

function Base.:(==)(phi1::PMCM, phi2::PMCM)
  domain(phi1) === domain(phi2) || return false
  codomain(phi1) === codomain(phi2) || return false
  return images(phi1) == images(phi2) 
end

function Hecke.coordinates(phi::PMCM)
  if !isnothing(phi.coordinates)
    return phi.coordinates
  end

  (f,g) = images(phi)

  df,dg = denominator(f), denominator(g)
  nf,ng = numerator(f), numerator(g)
  d = lcm(df,dg) #happening in QBar[x] so efficient

  R,(X,Y) = polynomial_ring(QQBar, [:X,:Y])

  to_R(poly) = sum(coeff(poly,i)(X) * Y^i for i in (0:degree(poly)); init = zero(R))

  coords = (to_R(nf) * div(d,df)(X), to_R(ng) * div(d,dg)(X), d(X))
  D = maximum(total_degree(poly) for poly in coords)

  phi.coordinates = (pol -> homogenise(pol;target_degree=D)).(coords)

  return phi.coordinates
end

function Hecke.degree(phi::PMCM)
  #[k(C1) : phi^* k(C2)] * [k(C2) : k(x2)] = [k(C1) : k(phi^*(x_2))] 
  #                                        = deg(phi^*(x_2) : C1 -> P1)

  rhs = degree(pole_divisor(images(phi)[1]))
  return divexact(rhs, degree(function_field(codomain(phi))))
end

Hecke.domain(f::PMCM) = f.domain
Hecke.codomain(f::PMCM) = f.codomain
images(f::PMCM) = f.images

######################################
#                                    #
#          Trace calculation         #
#                                    #
######################################


function trace_map(phi::PMCM)
  F2 = function_field(domain(phi))
  F1 = function_field(codomain(phi))
  x2 = F2(gen(base_field(F2)))

  bs1 = [gen(F1)^i for i in 0:(degree(F1) - 1)]
  n = length(bs1)
  pairing = zero_matrix(base_ring(F1), n, n)

  for i in 1:n, j in i:n
    value = trace(bs1[i] * bs1[j])
    pairing[i, j] = value
    pairing[j, i] = value
  end

  pairing_inv = inv(pairing)
  im_basis = [phi(b) for b in bs1]

  x_image = images(phi)[1]
  A = numerator(x_image)
  B = denominator(x_image)
  y2 = gen(F2)

  R, (x, y, T, S) = polynomial_ring(QQBar, [:x, :y, :T, :S])
  kt, t = rational_function_field(QQBar, :t)
  kts, Y = polynomial_ring(kt, :Y)

  #F = A - T * B
  F = sum(
    coeff(A, i)(x) * y^i for i in 0:degree(A);
    init = zero(R)
  ) - T * B(x)

  target_degree = degree(pole_divisor(x_image))
  target_degree > 0 || error("The image of x1 must be nonconstant")

  L = nothing
  x2_in_L = nothing
  chosen_c = nothing

  for c in 1:30
    w = c * x2 + y2
    g = minpoly(w)

    @assert all(
      isone(denominator(a)) for a in Hecke.coefficients(g)
    ) "w is not integral over k[x2]"

    G = sum(
      numerator(coeff(g, i))(x) * S^i for i in 0:degree(g);
      init = zero(R)
    )

    H = resultant(G, F(x, S - c*x, T, 0), 1)(0, 0, t, Y)
    iszero(H) && continue
    H = divexact(H, Hecke.leading_coefficient(H))

    Ht = sum(
      derivative(coeff(H, i)) * Y^i for i in 0:degree(H);
      init = zero(kts)
    )
    iszero(Ht) && continue

    H = divexact(H, gcd(H, Ht))
    H = divexact(H, Hecke.leading_coefficient(H))

    # condition for w to generate F2 over k(phi(x))
    degree(H) == target_degree || continue

    candidate_L, s = function_field(H, :s)
    Lx, x3 = polynomial_ring(candidate_L, :x3)

    # Recover x2 as an element of candidate_L.
    d = gcd(
      F(x3, s - c*x3, t, 0),
      G(x3, 0, 0, s)
    )

    degree(d) == 1 || continue

    L = candidate_L
    x2_in_L = L(-coeff(d, 0) / coeff(d, 1))
    chosen_c = c
    break
  end

  isnothing(x2_in_L) && error("No primitive element found for c in 1:30")
  y2_in_L = gen(L) - chosen_c * x2_in_L

  # Express an element of F2 in the new presentation L.
  function F2_to_L(f)
    num = numerator(f)
    value = zero(L)

    for i in degree(num):-1:0
      value = value * y2_in_L + coeff(num, i)(x2_in_L)
    end

    return value / denominator(f)(x2_in_L)
  end

  im_basis_in_L = [F2_to_L(b) for b in im_basis]
  x1 = F1(gen(base_ring(F1)))
  to_F1(a) = numerator(a)(x1) / denominator(a)(x1)

  function tr(f::AbstractAlgebra.Generic.AbsSimpleFunctionFieldElem)
    @assert parent(f) === F2

    f_in_L = F2_to_L(f)
    values = [
      to_F1(trace(b * f_in_L)) for b in im_basis_in_L
    ]
    coefficients = pairing_inv * values

    return sum(
      a * b for (a, b) in zip(coefficients, bs1);
      init = zero(F1)
    )
  end

  return MapFromFunc(F2,F1,tr)

end

