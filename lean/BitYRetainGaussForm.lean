module

public import BitYRetainGaussWidth
public import PrivateChronological

@[expose] public section

/-! Bound the actual Hermite basis and its quadratic form by the product
index of the two input representatives, independently of the Bézout witnesses. -/
namespace BitYRetainGauss
open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
variable {q : Form} {B : Basis} {m : ℤ}

open PrivateProductHNF PrivateIdealBasis
open ConcretePrivateMultiplier (index norm dot)
open KalaiClassLaw (Reduced)
variable {N : ℕ} {d : ℤ}


def limit (N : ℕ) : ℕ := (4*N)*(4*N)
def spanBudget (N : ℕ) : ℕ := (2+3*N)*limit N^2

def gen (I T : Reduced N) :=
  product (KalaiClassLaw.disc N) I.a T.a I.r T.r
def form (I T : Reduced N) := rawForm (horizontal (gen I T)) (adjust (gen I T))

theorem disc_negative (I : Reduced N) : KalaiClassLaw.disc N < 0 := by
  have h : I.a^2≤4*N := I.leading_square_bound
  have p := pow_pos I.positive 2
  unfold KalaiClassLaw.disc
  omega

theorem det_index (I T : Reduced N) :
    index (horizontal (gen I T)) (adjust (gen I T)) = (I.a:ℤ)*(T.a:ℤ)^2 := by
  have det := (entry_data (disc_negative I) I T).2.1
  unfold entry at det
  dsimp only at det
  rw [transform_det] at det
  exact det

theorem det_le (I T : Reduced N) :
    (I.a:ℤ)*(T.a:ℤ)^2 ≤ (limit N:ℤ) := by
  have u : I.a^2≤4*N := I.leading_square_bound
  have v : T.a^2≤4*N := T.leading_square_bound
  have a : I.a≤4*N := by nlinarith
  exact_mod_cast (Nat.mul_le_mul a v)

theorem hnf (I T : Reduced N) :
    let z := horizontal (gen I T)
    let w := adjust (gen I T)
    0<z.re ∧ z.re≤(limit N:ℤ) ∧ z.im=0 ∧
      0≤w.re ∧ w.re<z.re ∧ 0<w.im ∧ w.im≤(limit N:ℤ) := by
  intro z w
  have rank := product_rank (d:=KalaiClassLaw.disc N) I.a T.a I.r T.r I.positive T.positive
  have pos : 0<z.re := horizontal_pos rank.2
  have p : 0<(vertical (gen I T)).im := vertical_pos rank.1
  have ei : w.im=(vertical (gen I T)).im := by simp [w,adjust,horizontal_im]
  have er : w.re=(vertical (gen I T)).re % z.re := by
    rw [Int.emod_def]
    simp [w,z,adjust,mul_comm]
  have u := (det_index I T).trans_le (det_le I T)
  rw [determinant] at u
  refine ⟨pos,(le_mul_of_one_le_right pos.le p).trans u,horizontal_im _,?_⟩
  rw [ei,er]
  exact ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos,p,
    (le_mul_of_one_le_left p.le pos).trans u⟩

theorem positive (I T : Reduced N) : Positive (form I T) := by
  have pos := (hnf I T).1
  have h := disc_negative I
  constructor
  · exact norm_pos h (fun e=>by rw [e] at pos; exact lt_irrefl _ pos)
  · unfold form
    rw [rawDisc,det_index]
    have a : 0<(I.a:ℤ) := Int.natCast_pos.mpr I.positive
    have t : 0<(T.a:ℤ) := Int.natCast_pos.mpr T.positive
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

theorem trace_bound (I T : Reduced N) :
    (form I T).1+(form I T).2.2 ≤ (spanBudget N:ℤ) := by
  let z := horizontal (gen I T)
  let w := adjust (gen I T)
  obtain ⟨p,b,eq,u,v,c,f⟩ := hnf I T
  have z2 := mul_self_le_mul_self p.le b
  have w2 := mul_self_le_mul_self u (v.le.trans b)
  have i2 := mul_self_le_mul_self c.le f
  have r := mul_le_mul_of_nonneg_left i2 (by positivity : 0≤3*(N:ℤ))
  change ConcretePrivateMultiplier.norm z + ConcretePrivateMultiplier.norm w ≤ _
  unfold ConcretePrivateMultiplier.norm spanBudget
  change z.im=0 at eq
  rw [eq]
  unfold KalaiClassLaw.disc
  push_cast
  dsimp only [z,w]
  linarith only [z2,w2,r]

end BitYRetainGauss
#print axioms BitYRetainGauss.trace_bound
