module

public import BitGenusCMDyadicDegree

@[expose] public section

/-! A cyclic test at one division point forces a relation among five maps. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {A : G → I → K} {B : H → J → K}
open BitGenusPeriodic

abbrev Killed (G : Type) [AddCommGroup G] (n : ℕ) := {x : G // n • x = 0}

variable (f : Fin 5 → G →+ H)
def lin (v : Fin 5 → ℤ) := combine f Finset.univ v

theorem lin_sub (u v : Fin 5 → ℤ) : lin f (u-v) = lin f u - lin f v := by
  simp only [lin,combine,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem lin_smul (u : Fin 5 → ℤ) (m : ℕ) : lin f (fun i => (m:ℤ)*u i) = m • lin f u := by
  simp only [lin,combine,mul_smul,natCast_zsmul,Finset.smul_sum]


theorem collide (s r : ℕ) (big : r*4 < s*5) (x : Killed G (2^r))
    (bound : Nat.card (Killed H (2^r)) = (2^r)^4) :
    ∃ v : Fin 5 → ℤ, v ≠ 0 ∧ (∀ i, -(2^s) ≤ v i ∧ v i ≤ 2^s) ∧ lin f v x.val = 0 := by
  let : Finite (Killed H (2^r)) := (Nat.card_ne_zero.mp (by rw [bound];positivity)).2
  let lift := fun (u : Fin 5 → Fin (2^s)) i => ((u i).val : ℤ)
  let g := fun u => (⟨lin f (lift u) x.val,by rw [← map_nsmul,x.property,map_zero]⟩ :
    Killed H (2^r))
  have no : ¬ Function.Injective g := by
    intro h
    have t := Nat.card_le_card_of_injective g h
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,bound,← pow_mul,← pow_mul] at t
    exact (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) big).not_ge t
  unfold Function.Injective at no
  push Not at no
  obtain ⟨u,v,eq,ne⟩ := no
  refine ⟨lift u-lift v,fun e => ne ?_,fun i => ?_,?_⟩
  · exact funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun (sub_eq_zero.mp e) i))
  · have hu : ((u i).val : ℤ) < 2^s := by exact_mod_cast (u i).isLt
    have hv : ((v i).val : ℤ) < 2^s := by exact_mod_cast (v i).isLt
    simp only [Pi.sub_apply,lift];omega
  rw [lin_sub,AddMonoidHom.sub_apply,sub_eq_zero]
  exact congrArg Subtype.val eq

theorem finite_zero (div : ∀ n : ℕ, 0 < n → ∀ x : G, ∃ y, n • y = x)
    (g : G →+ H) (h : (Set.range g).Finite) : g = 0 := by
  let : Finite g.range := h.to_subtype
  let : Fintype g.range := Fintype.ofFinite _
  ext x
  obtain ⟨y,rfl⟩ := div (Fintype.card g.range) Fintype.card_pos x
  rw [map_nsmul]
  exact congrArg Subtype.val (card_nsmul_eq_zero (x := g.rangeRestrict y))

omit [AddCommGroup H] in
theorem killed_grid (size : Nat.card (Killed G (2^n)) = (2^n)^4) :
    ∃ s : Finset G, s.card = (2^n)^4 ∧ ∀ x ∈ s, (2^n:ℕ) • x = 0 := by
  let S := {x : G | (2^n:ℕ) • x = 0}
  have h : S.Finite := Set.finite_coe_iff.mp (Nat.card_ne_zero.mp
    (show Nat.card (Killed G (2^n)) ≠ 0 by rw [size];positivity)).2
  exact ⟨h.toFinset,by rw [← Set.ncard_eq_toFinset_card S h,← Nat.card_coe_set_eq];exact size,
    fun _ i => h.mem_toFinset.mp i⟩

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.collide
