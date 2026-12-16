module

public import LPPIntegralTrace

@[expose] public section

/-! Astra 6.2. Determinants of pairs in a quadratic order and their products.
The top-coordinate pairing is unimodular even at primes dividing the discriminant. -/
noncomputable section
namespace BitGenusNormCoordinates
open LPPQuadraticOrder
variable {A : Type*} [CommRing A] [Nontrivial A] (t n : A)
local notation "B" => Order t n
local notation "c" => coordinate t n
local notation "m" => algebraMap A B
local notation "w" => gen t n

def determinant (x y : B) : A := c x 0 * c y 1 - c x 1 * c y 0

theorem mul_expand (x y : B) :
    x*y = m (c x 0*c y 0 - n*c x 1*c y 1) +
      m (c x 0*c y 1+c x 1*c y 0+t*c x 1*c y 1)*w := by
  calc
    x*y = (m (c x 0)+m (c x 1)*w)*(m (c y 0)+m (c y 1)*w) :=
      congrArg₂ (·*·) (coordinateExpand t n x).symm (coordinateExpand t n y).symm
    _ = _ := by
      simp only [map_sub,map_add,map_mul]
      linear_combination m (c x 1)*m (c y 1)*(genSq t n)

theorem top_mul (x y : B) :
    c (x*y) 1=c x 0*c y 1+c x 1*c y 0+t*c x 1*c y 1 := by
  calc
    _ = _ := congrArg (fun z => c z 1) (mul_expand t n x y)
    _ = _ := by rw [coordinateAffine,if_neg (by decide : (1:Fin 2)≠0)]

theorem determinant_product (x y u v : B) :
    determinant t n x y * determinant t n u v =
      c (x*v) 1*c (y*u) 1 - c (x*u) 1*c (y*v) 1 := by
  simp only [top_mul,determinant]
  ring

def conjugate (x : B) : B := m (c x 0 + t*c x 1) - m (c x 1)*w

private theorem times_gen (y : B) : w*y=m (-n*c y 1)+m (c y 0+t*c y 1)*w := by
  calc
    _ = w*(m (c y 0)+m (c y 1)*w) := congrArg (w*·) (coordinateExpand t n y).symm
    _ = _ := by
      simp only [map_neg,map_add,map_mul]
      linear_combination m (c y 1)*(genSq t n)

theorem times_conjugate (x y : B) :
    x*conjugate t n y=m (determinant t n x (w*y))-m (determinant t n x y)*w := by
  have zeroCoord : c (w*y) 0 = -n*c y 1 := by rw [times_gen,coordinateAffine,if_pos rfl]
  have oneCoord : c (w*y) 1 = c y 0+t*c y 1 := by
    rw [times_gen,coordinateAffine,if_neg (by decide : (1:Fin 2)≠0)]
  simp only [determinant,zeroCoord,oneCoord,conjugate,map_sub,map_add,map_mul,map_neg]
  nth_rewrite 1 [←coordinateExpand t n x]
  linear_combination -m (c x 1)*m (c y 1)*(genSq t n)

end BitGenusNormCoordinates
set_option linter.hashCommand false in
#print axioms BitGenusNormCoordinates.determinant_product
set_option linter.hashCommand false in
#print axioms BitGenusNormCoordinates.times_conjugate
