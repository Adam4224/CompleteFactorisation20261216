module

public import BitGenusCMExtrema

@[expose] public section

/-! The c-torsion of a quotient of the torsion group by an arbitrary
subgroup has at most c^4 elements. Count on a finite grid, without
assuming the subgroup is divisible. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

abbrev Grid (L : Periods M) (n : ℕ) := {x : L.Torus // n • x = 0}

instance gridFinite (n : ℕ) [NeZero n] : Finite (L.Grid n) :=
  L.division_finite (NeZero.pos n)

def gridPoint (L : Periods M) (n : ℕ) [NeZero n] (t : Digits n) : L.Grid n :=
  ⟨L.proj (L.divide n (L.nth n t)),by rw [← map_nsmul,L.divide_mul (NeZero.ne n),L.proj_period]⟩

theorem gridCard (L : Periods M) (n : ℕ) [NeZero n] : Nat.card (L.Grid n) ≤ n^4 := by
  have surj : Function.Surjective (L.gridPoint n) := by
    rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := L.proj_onto x
    rw [← map_nsmul,L.proj_zero] at hx
    obtain ⟨m,hm⟩ := hx
    obtain ⟨t,b,rfl⟩ := L.mod_n (n := n) m
    have e : z = L.divide n (L.nth n t) + L.ι b := by
      have h : divV n (L.ι (L.nth n t + n • b)) = z := by rw [hm,divV_mul]
      exact h.symm.trans ((L.divide_sum _ _).trans (by rw [L.divide_period]))
    exact ⟨t,Subtype.ext (by change L.proj _ = L.proj z; rw [e,map_add,L.proj_period,add_zero])⟩
  have h := Nat.card_le_card_of_surjective _ surj
  simpa [Nat.card_eq_fintype_card,Digits,ZMod.card] using h

theorem collision {I : Type} [Fintype I] {c : ℕ} [NeZero c] (f : I → L.Torus)
    (h : ∀ i, c • f i = 0) (size : c^4 < Fintype.card I) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! no
  have le := Nat.card_le_card_of_injective (fun i => (⟨f i,h i⟩ : L.Grid c))
    (fun i j e => by_contra fun ne => no i j ne (congrArg Subtype.val e))
  rw [Nat.card_eq_fintype_card] at le
  exact size.not_ge (le.trans (L.gridCard c))

theorem coset_bound {I : Type} [Fintype I] (H : AddSubgroup L.Torus) {c n : ℕ}
    [NeZero n] [NeZero c] (x : I → L.Torus) (hx : ∀ i, n • x i = 0)
    (hc : ∀ i, c • x i ∈ H) (dis : ∀ i j, x i - x j ∈ H → i = j) :
    Fintype.card I ≤ c^4 := by
  let K := {u : L.Grid n // u.val ∈ H}
  have : Nonempty K := ⟨⟨⟨0,smul_zero _⟩,H.zero_mem⟩⟩
  let b (a : I × K) := x a.1 + a.2.val.val
  have bn (a) : n • b a = 0 := by unfold b; rw [smul_add,hx,a.2.val.property,add_zero]
  have bc (a) : c • b a ∈ H := by
    unfold b
    rw [smul_add]
    exact H.add_mem (hc _) (H.nsmul_mem a.2.property _)
  let second (a : I × K) : K :=
    ⟨⟨c • b a,by rw [smul_comm, bn,smul_zero]⟩,bc a⟩
  let lift (u : K) := divV c (L.lift u.val.val)
  have ls (u) : c • L.proj (lift u) = u.val.val := by
    unfold lift
    rw [← map_nsmul,mul_divV,proj_lift]
  let first (a : I × K) : L.Grid c :=
    ⟨b a - L.proj (lift (second a)),by rw [smul_sub,ls]; exact sub_self _⟩
  have inj : Function.Injective (fun a : I × K => (first a,second a)) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨he,hs⟩ := Prod.mk.inj e
    have hb := congrArg Subtype.val he
    change b (i,u) - L.proj (lift (second (i,u))) = b (j,v) - L.proj (lift (second (j,v))) at hb
    rw [hs,sub_left_inj] at hb
    change x i + u.val.val = x j + v.val.val at hb
    have ij : i = j := dis i j (by
      rw [show x i - x j = v.val.val-u.val.val by
        rw [← (show x i + u.val.val - v.val.val = x j from sub_eq_iff_eq_add.mpr hb)] ; abel]
      exact H.sub_mem v.property u.property)
    subst j
    have eq : u = v := Subtype.ext (Subtype.ext (add_left_cancel hb))
    rw [eq]
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α := I)] at le
  exact (Nat.le_of_mul_le_mul_right le Nat.card_pos).trans (L.gridCard _)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.coset_bound
