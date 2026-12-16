module

public import OriginalRational
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! Astra 6.2. Weighted rational energy for deterministic weights on
prime denominators. The same weight follows a denominator through the
ratio-to-product identity and the prime large sieve. -/
noncomputable section
namespace NativeWeightedRationalEnergy

open Finset RationalProjection ResidueEnergy OriginalRational
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 12500

variable {X V B G H : Type*}

theorem ratioEnergy [DecidableEq G] [Fintype G] [CommGroup G] (vs : Finset V) (bs : Finset B)
    (v : V→G) (b : B→G) (w : B→ℝ) :
    (∑ g : G,(bucket (vs ×ˢ bs) (fun z=>v z.1/b z.2) (fun z=>w z.2) g)^2)=
    ∑ g : G,(bucket (vs ×ˢ bs) (fun z=>v z.1*b z.2) (fun z=>w z.2) g)^2 := by
  rw [weightedCollisions,weightedCollisions]
  simp only [sum_product]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=bs) (t:=vs)]
  conv_rhs => rw [sum_comm (s:=bs) (t:=vs)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro z _
  by_cases e : v i/b z=v j/b u
  · rw [if_pos e,if_pos (div_eq_div_iff_mul_eq_mul.mp e),mul_comm]
  · rw [if_neg e,if_neg (fun h=>e (div_eq_div_iff_mul_eq_mul.mpr h))]

theorem marginal [DecidableEq G] [DecidableEq H] [Fintype G] (s : Finset X) (key : X→G×H) (w : X→ℝ) (h : H) :
    ∑g : G,bucket s key w (g,h)=bucket s (fun x=>(key x).2) w h := by
  unfold bucket
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  obtain ⟨a,b,e⟩ : ∃a b,key x=(a,b) := ⟨_,_,rfl⟩
  by_cases hb : b=h <;> simp [e,Prod.mk.injEq,hb]

def markedEnergy [DecidableEq G] [DecidableEq H] [Fintype G] [Fintype H] (s : Finset X) (key : X→G×H) (w : X→ℝ) : ℝ :=
  ∑h : H,∑g : G,(bucket s key w (g,h)-bucket s (fun x=>(key x).2) w h/(Fintype.card G))^2

theorem markedIdentity [DecidableEq G] [DecidableEq H] [Fintype G] [Nonempty G] [Fintype H]
    (s : Finset X) (key : X→G×H) (w : X→ℝ) :
    markedEnergy s key w=(∑z : G×H,(bucket s key w z)^2)-
      (∑h : H,(bucket s (fun x=>(key x).2) w h)^2)/(Fintype.card G) := by
  unfold markedEnergy
  have each (h : H) := centered (fun g : G=>bucket s key w (g,h))
  simp only [marginal] at each
  simp_rw [each]
  rw [sum_sub_distrib,←sum_div,Fintype.sum_prod_type,sum_comm]

theorem markedRatioToProduct [DecidableEq G] [DecidableEq H] [Fintype G] [CommGroup G] [Fintype H] [CommGroup H]
    (vs : Finset V) (bs : Finset B) (v : V→G×H) (b : B→G×H) (w : B→ℝ) :
    markedEnergy (vs ×ˢ bs) (fun z=>v z.1/b z.2) (fun z=>w z.2)=
    markedEnergy (vs ×ˢ bs) (fun z=>v z.1*b z.2) (fun z=>w z.2) := by
  rw [markedIdentity,markedIdentity]
  congr 1
  · exact ratioEnergy vs bs v b w
  · congr 1
    exact ratioEnergy vs bs (fun i=>(v i).2) (fun j=>(b j).2) w

def weightedMultiplicity (vs bs : Finset ℕ) (w : ℕ→ℝ) : ℕ→ℝ :=
  bucket (vs ×ˢ bs) (fun z=>z.1*z.2) (fun z=>w z.2)

theorem coefficientBound {T : ℕ} (vs bs s : Finset ℕ) (w : ℕ→ℝ)
    (pos : ∀v∈vs,0<v) (prime : ∀b∈bs,b.Prime) (bound : ∀j∈s,j≤T)
    (range : ∀v∈vs,∀b∈bs,v*b∈s) :
    (∑j∈s,(weightedMultiplicity vs bs w j)^2)≤
      (T.size:ℝ)*((vs.card:ℝ)*(∑b∈bs,(w b)^2)) := by
  let F := fun j=>(vs ×ˢ bs).filter (fun z : ℕ×ℕ=>z.1*z.2=j)
  have per (j : ℕ) (hj : j∈s) : (weightedMultiplicity vs bs w j)^2≤
      (T.size:ℝ)*(∑z∈F j,(w z.2)^2) := by
    have cardF : ((F j).card:ℝ)≤T.size := by
      rw [←multiplicityCard]
      exact multiplicitySize vs bs pos prime j (bound j hj)
    rw [weightedMultiplicity,bucket,←sum_filter]
    exact (sq_sum_le_card_mul_sum_sq (s:=F j) (f:=fun z=>w z.2)).trans
      (mul_le_mul_of_nonneg_right cardF (sum_nonneg (fun _ _=>sq_nonneg _)))
  apply (sum_le_sum per).trans_eq
  rw [←mul_sum]
  congr 1
  rw [show (∑j∈s,∑z∈F j,(w z.2)^2)=∑z∈vs ×ˢ bs,(w z.2)^2 from
    sum_fiberwise_of_maps_to (fun z hz=>range _ (mem_product.mp hz).1 _ (mem_product.mp hz).2) _]
  simp [sum_product]

end NativeWeightedRationalEnergy
