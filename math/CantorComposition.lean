module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Exact Cantor composition and the common-divisor
argument at a smooth odd-characteristic quintic, including repeated
and opposite inputs. -/
noncomputable section
namespace CantorComposition
variable {R : Type*} [CommRing R] [IsDomain R]

structure Input (R : Type*) [CommRing R] where
  f : R
  d : R
  a : R
  b : R
  c : R
  v₁ : R
  v₂ : R
  A : R
  B : R
  i : R
  j : R
  k : R
  nonzero : d≠0
  sum : v₁+v₂=d*c
  first : d*a*A=f-v₁^2
  second : d*b*B=f-v₂^2
  bezout : i*a+j*b+k*c=1

namespace Input
variable (g : Input R)

def C := g.v₁*g.c+g.a*g.A
def W := g.i*g.a*g.v₂+g.j*g.b*g.v₁+g.k*g.C
def P := g.i*(g.v₂-g.v₁)+g.k*g.A
def Q := g.j*(g.v₁-g.v₂)+g.k*g.B
def S := g.i*g.B+g.j*g.A

theorem numerator : g.d*g.C=g.f+g.v₁*g.v₂ := by
  dsimp only [C];linear_combination g.first-g.v₁*g.sum

theorem right : g.C=g.v₂*g.c+g.b*g.B := by
  apply mul_left_cancel₀ g.nonzero
  linear_combination g.numerator-g.second+g.v₂*g.sum

theorem leftDifference : g.W-g.v₁=g.a*g.P := by
  dsimp only [W,P,C];linear_combination g.v₁*g.bezout

theorem rightDifference : g.W-g.v₂=g.b*g.Q := by
  dsimp only [W,Q];rw [g.right];linear_combination g.v₂*g.bezout

theorem offset : g.C-g.c*g.W=g.a*g.b*g.S := by
  dsimp only [W,S]
  have left : g.C=g.v₁*g.c+g.a*g.A := rfl
  linear_combination -g.C*g.bezout+g.i*g.a*g.right+g.j*g.b*left

theorem polynomial : g.f-g.W^2=g.a*g.b*(g.d*g.S-g.P*g.Q) := by
  calc
    _ = g.d*(g.C-g.c*g.W)-(g.W-g.v₁)*(g.W-g.v₂) := by linear_combination -g.numerator-g.W*g.sum
    _ = _ := by rw [g.leftDifference,g.rightDifference,g.offset];ring

theorem combination : g.i*g.Q+g.j*g.P-g.k*g.S=0 := by dsimp only [Q,P,S];ring

theorem primitive (f : Squarefree g.f) (odd : IsUnit (2:R)) {h : R}
    (hd : h∣g.d) (hp : h∣g.P) (hq : h∣g.Q) (hs : h∣g.S) : IsUnit h := by
  have plus : h∣g.v₁+g.v₂ := g.sum ▸ dvd_mul_of_dvd_left hd g.c
  have dif : h∣g.v₂-g.v₁ := by
    rw [show g.v₂-g.v₁=g.a*g.P-g.b*g.Q by linear_combination g.leftDifference-g.rightDifference]
    exact dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  have twice : h∣2*g.v₁ := by
    rw [show 2*g.v₁=(g.v₁+g.v₂)-(g.v₂-g.v₁) by ring]
    exact dvd_sub plus dif
  have one : h∣g.v₁ := odd.dvd_mul_left.mp twice
  have w : h∣g.W := by
    rw [show g.W=g.v₁+g.a*g.P by linear_combination g.leftDifference]
    exact dvd_add one (dvd_mul_of_dvd_right hp _)
  have cycle := dvd_sub (mul_dvd_mul hd hs) (mul_dvd_mul hp hq)
  have core := dvd_mul_of_dvd_right cycle (g.a*g.b)
  have sq : h*h∣g.W^2 := by simpa only [pow_two] using mul_dvd_mul w w
  apply f h
  rw [show g.f=(g.a*g.b)*(g.d*g.S-g.P*g.Q)+g.W^2 by linear_combination g.polynomial]
  exact dvd_add core sq

theorem reduction {f U V U' l h : R} (sf : Squarefree f) (curve : f-V^2=l*U*U')
    (hu : h∣U) (hu' : h∣U') (hv : h∣V) : IsUnit h := by
  apply sf h
  rw [show f=l*(U*U')+V*V by linear_combination curve]
  exact dvd_add (dvd_mul_of_dvd_right (mul_dvd_mul hu hu') _) (mul_dvd_mul hv hv)

end Input
end CantorComposition
#print axioms CantorComposition.Input.polynomial
#print axioms CantorComposition.Input.primitive
#print axioms CantorComposition.Input.reduction
