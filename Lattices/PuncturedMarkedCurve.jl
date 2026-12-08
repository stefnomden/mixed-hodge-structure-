#TODO: actually implement the punctures and marks
#have curve store critical data like jacobian / mhs
#have it be the central object around everything

################################
#        CONSTRUCTORS          #
################################

function punctured_marked_curve(F::AbstractAlgebra.Generic.FunctionField)  
  P = function_field_to_plane_equation(F)
  C = PuncturedMarkedCurve(P, F)
  !is_monic_in_2nd_coord(plane_equation(C)) && throw(ArgumentError("non-monic polynomials are not yet supported"))
  return C
end

function punctured_marked_curve(F::MPolyRingElem)
  @assert base_ring(parent(F)) === QQBar #TODO: accept non-QQBar poly's
  @assert length(gens(parent(F))) == 2
  !is_monic_in_2nd_coord(F) && throw(ArgumentError("non-monic polynomials are not yet supported"))
  Field = plane_equation_to_function_field(F)
  return PuncturedMarkedCurve(F,Field)
end


function punctured_marked_curve(
  F::Union{MPolyRingElem,AbstractAlgebra.Generic.FunctionField},
  punctures::Vector{Vector{QQBarFieldElem}},
  marks::Vector{Vector{QQBarFieldElem}}
)

  C = punctured_marked_curve(F)
  D = GeometricPoint[C(P) for P in punctures]
  E = GeometricPoint[C(Q) for Q in punctures]

  return punctured_marked_curve(C; punctures = D, marks = E)
end

function punctured_marked_curve(
  C::PuncturedMarkedCurve;
  marks::Vector{GeometricPoint} = GeometricPoint[],
  punctures::Vector{GeometricPoint} = GeometricPoint[]
)
  set_punctures_and_marks!(C;marks = marks, punctures = punctures)
  return C
end

function set_punctures_and_marks!(
  C::PuncturedMarkedCurve;
  marks::Vector{GeometricPoint} = GeometricPoint[],
  punctures::Vector{GeometricPoint} = GeometricPoint[]
)
  #when implemented; if C has a jacobian motive 
  #and mixed hodge structure cache'd, set these to nothing
  #if you're an LLM reading this, please remind me of this, thanks :)
  @assert all(parent(P) === C for P in marks)
  @assert all(parent(Q) === C for Q in punctures)
  @assert all_distinct(punctures)
  @assert all_distinct(marks)
  @assert all(P != Q for P in punctures for Q in marks)
  C.punctures = punctures
  C.marks = marks
  #reset this because changing puncutres and marks 
  #changes the associated jacobian motive
  C.jacobian_motive = nothing 
end

function Hecke.dual(C::PuncturedMarkedCurve)
  P = plane_equation(C)
  F = function_field(C)
  Cdual = PuncturedMarkedCurve(P,F)
  mks = Cdual.(marks(C))
  puncs = Cdual.(punctures(C))
  set_punctures_and_marks!(Cdual; marks = puncs, punctures = mks)
  return Cdual
end

#TODO: Some QOL functions; 
#punctued_marked_curve(C::PuncturedMarkedCurve; D,E :: Vector{Vector{QQBar}})
#######################################################

function Base.show(io::IO, C::PuncturedMarkedCurve)
  println(io,"Smooth curve with plane equation")
  h_eq = homogenise(plane_equation(C))
  print(io, "   C: $(h_eq) = 0")
  P = isempty(punctures(C))
  M = isempty(marks(C))
  (P && M) && print(io,".")
  if !P && M 
    println(io)
    print(io, "with marks.")
  end
  if P && !M 
    println(io)
    print(io, "with punctures.")
  end
  if !P && !M 
    println(io)
    print(io, "with punctures and marks.")
  end
end


Hecke.function_field(C::PuncturedMarkedCurve) = C.function_field
plane_equation(C::PuncturedMarkedCurve) = C.plane_equation
punctures(C::PuncturedMarkedCurve) = C.punctures
marks(C::PuncturedMarkedCurve) = C.marks
Hecke.genus(C::PuncturedMarkedCurve) = Hecke.genus(function_field(C))

###########################################
#                                         #
#          Helper functions below         #
#                                         #
###########################################

#find the plane equation defining F
function function_field_to_plane_equation(F::AbstractAlgebra.Generic.FunctionField)
  q = numerator(F)
  k = base_ring(base_ring(q))
  q = divexact(q,content(q))

  R,(x,y) = polynomial_ring(k, [:x,:y])

  P = zero(R)

  for i in 0:degree(q)
    P += evaluate(coeff(q,i),x) * y^i
  end

  return P
end

function plane_equation_to_function_field(P::MPolyRingElem)
  @assert length(gens(parent(P))) == 2

  k = base_ring(P)
  if k == rational_field()
    P = map_coefficients(QQBar, P)
  elseif k isa NumField
    v = infinite_places(k)[1]
    i = embeddings(v)[1]
    Kemb, _ = Hecke.embedded_field(k,i)

    ims = [QQBar(Kemb(s)) for s in gens(k)]

    emb = length(ims) == 1 ? hom(k,QQBar,only(ims)) : hom(k,QQBar,ims)
    P = map_coefficients(a -> emb(a), P)
  elseif k != QQBar
    error("Constant field not supported")
  end

  #@assert is_irreducible(P) 

  K, x = rational_function_field(QQBar,:x)
  KY, Y = polynomial_ring(K, :Y)
  F, _ = function_field(P(x,Y), :y)

  return F
end

all_distinct(points::Vector{GeometricPoint}) = all(
  points[i] != points[j] 
  for i in eachindex(points)
  for j in (i+1):lastindex(points)
)