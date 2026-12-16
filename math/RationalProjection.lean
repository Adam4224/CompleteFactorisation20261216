module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. An exact conversion of the ratio population's nonprincipal
energy into variance of product counts, retaining the marked modulus. -/
open Finset
open scoped BigOperators
namespace RationalProjection

variable {X G : Type*} [DecidableEq G]
noncomputable def hist (s : Finset X) (key : X → G) (g : G) : ℝ :=
  ∑ x ∈ s, if key x = g then 1 else 0

noncomputable def bucket (s : Finset X) (key : X → G) (a : X → ℝ) (g : G) : ℝ :=
  ∑ x ∈ s, if key x = g then a x else 0

theorem bucketSum [Fintype G] (s : Finset X) (key : X → G) (a : X → ℝ) :
    ∑ g : G, bucket s key a g = ∑ x ∈ s, a x := by
  classical
  unfold bucket
  rw [sum_comm]
  simp

theorem weightedCollisions [Fintype G] (s : Finset X) (key : X → G) (a : X → ℝ) :
    ∑ g : G, (bucket s key a g)^2 =
    ∑ x ∈ s, ∑ y ∈ s, (if key x=key y then a x*a y else 0) := by
  classical
  let ind (x : X) (g : G) : ℝ := if key x=g then a x else 0
  calc
    _ = ∑ g : G, ∑ x ∈ s, ∑ y ∈ s, ind x g * ind y g := by
      dsimp only [bucket,ind]; simp_rw [sq, sum_mul, mul_sum]
    _ = ∑ x ∈ s, ∑ y ∈ s, ∑ g : G, ind x g * ind y g := by
      rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      by_cases he : key x=key y <;> simp [ind,ite_mul,mul_ite,he,eq_comm]

theorem collisions [Fintype G] (s : Finset X) (key : X → G) :
    ∑ g : G, (hist s key g)^2 =
    ∑ x ∈ s, ∑ y ∈ s, (if key x = key y then (1:ℝ) else 0) := by
  classical
  let ind (x : X) (g : G) : ℝ := if key x=g then 1 else 0
  calc
    _ = ∑ g : G, ∑ x ∈ s, ∑ y ∈ s, ind x g * ind y g := by
      dsimp only [hist,ind]; simp_rw [sq, sum_mul, mul_sum]
    _ = ∑ x ∈ s, ∑ y ∈ s, ∑ g : G, ind x g * ind y g := by
      rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      simp [ind,ite_mul]

variable {V B : Type*} {H : Type*} [DecidableEq H]

theorem ratioEnergy [Fintype G] [CommGroup G] (vs : Finset V) (bs : Finset B) (v : V → G) (b : B → G) :
    (∑ g : G, (hist (vs ×ˢ bs) (fun z => v z.1 / b z.2) g)^2) =
    ∑ g : G, (hist (vs ×ˢ bs) (fun z => v z.1 * b z.2) g)^2 := by
  classical
  rw [collisions,collisions]
  simp only [sum_product]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := bs) (t := vs)]
  conv_rhs => rw [sum_comm (s := bs) (t := vs)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro w _
  split <;> rename_i e
  · exact (if_pos (div_eq_div_iff_mul_eq_mul.mp e)).symm
  · exact (if_neg (fun he => e (div_eq_div_iff_mul_eq_mul.mpr he))).symm

theorem marginal [Fintype G] (s : Finset X) (key : X → G × H) (h : H) :
    (∑ g : G, hist s key (g,h)) = hist s (fun x => (key x).2) h := by
  classical
  unfold hist
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  obtain ⟨a,b,e⟩ : ∃ a b, key x=(a,b) := ⟨_,_,rfl⟩
  by_cases hb : b=h <;> simp [e,Prod.mk.injEq,hb]

theorem centered [Fintype G] [Nonempty G] (f : G → ℝ) :
    ∑ g : G, (f g - (∑ a : G, f a)/(Fintype.card G))^2 =
    (∑ g : G, (f g)^2) - (∑ a : G, f a)^2/(Fintype.card G) := by
  have n : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [sub_sq]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← mul_sum]
  field_simp
  ring

theorem meanMinimizes [Fintype G] [Nonempty G] (f : G → ℝ) (c : ℝ) :
    ∑ g : G, (f g - (∑ a : G, f a)/(Fintype.card G))^2 ≤ ∑ g : G, (f g-c)^2 := by
  rw [centered]
  have n : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  simp_rw [sub_sq]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ,nsmul_eq_mul,← sum_mul,← mul_sum]
  apply le_of_mul_le_mul_left _ n
  have cancel (b : ℝ) : (Fintype.card G : ℝ) * (b^2/(Fintype.card G)) = b^2 := by field_simp
  rw [mul_sub,cancel]
  nlinarith only [sq_nonneg ((∑ a : G, f a)-(Fintype.card G : ℝ)*c)]

noncomputable def markedEnergy [Fintype G] [Fintype H] (s : Finset X) (key : X → G × H) :=
  ∑ h : H, ∑ g : G,
    (hist s key (g,h) - hist s (fun x => (key x).2) h/(Fintype.card G))^2

theorem markedIdentity [Fintype G] [Nonempty G] [Fintype H] (s : Finset X) (key : X → G × H) :
    markedEnergy s key = (∑ p : G × H, (hist s key p)^2) -
      (∑ h : H, (hist s (fun x => (key x).2) h)^2)/(Fintype.card G) := by
  unfold markedEnergy
  have each (h : H) := centered (fun g : G => hist s key (g,h))
  simp only [marginal] at each
  simp_rw [each]
  rw [sum_sub_distrib, ← sum_div, Fintype.sum_prod_type, sum_comm]

/-- The projection retains the second residue. Its two copies of each
denominator are exchanged in the collision count for each of the two energies. -/
theorem markedRatioToProduct [Fintype G] [CommGroup G] [Fintype H] [CommGroup H]
    (vs : Finset V) (bs : Finset B) (v : V → G × H) (b : B → G × H) :
    markedEnergy (vs ×ˢ bs) (fun z => v z.1 / b z.2) =
    markedEnergy (vs ×ˢ bs) (fun z => v z.1 * b z.2) := by
  rw [markedIdentity, markedIdentity, ratioEnergy vs bs v b]
  change _ - (∑ h : H, (hist (vs ×ˢ bs) (fun z => (v z.1).2 / (b z.2).2) h)^2)/_ = _
  rw [ratioEnergy vs bs (fun i => (v i).2) (fun j => (b j).2)]
  rfl

end RationalProjection
#print axioms RationalProjection.markedRatioToProduct
