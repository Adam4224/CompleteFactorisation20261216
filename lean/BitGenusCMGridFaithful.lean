module

public import BitGenusCMIntegralScalar
public import BitGenusCMRecovery

@[expose] public section

/-! No nonzero scalar kills the full dyadic tower. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} {I J L : Pairs p a b} {c d : CM p a b}
open LPPNativeDeligne BitGenusRosati LPPWeilBox
open BitGenusCM.CM LPPWeilRootPairing

theorem vanish_dyadic (z : ℤ) (h : ∀ r : ℕ, (2^r:ℤ) ∣ z) : z = 0 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt z.natAbs (by decide : (1:ℕ)<2)
  by_contra ne
  have e := Int.natAbs_dvd_natAbs.mpr (h k)
  exact hk.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (by simpa using e))

theorem unit_cm (R : Regular p a b) (nz : c ≠ 0) : IsUnit c := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let e := quarticEquiv R.large R.box R.regular
  have ne : e.symm c ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr nz
  simpa only [AlgEquiv.apply_symm_apply] using (isUnit_iff_ne_zero.mpr ne).map e

namespace Sends
variable (h : Sends I J c)

theorem faithful (R : Regular p a b) (odd : Odd p) (z : h.induced = 0) : c = 0 := by
  let x := latticeBasis R I 0
  have ne : x.val ≠ 0 := fun e => (latticeBasis R I).ne_zero 0 (Subtype.ext e)
  have e : h.lattice x = 0 := by
    let B := latticeBasis R J
    apply B.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply]
    apply vanish_dyadic
    intro r
    have t := h.dyadic_val R odd r x
    rw [z,AddMonoidHom.zero_apply] at t
    obtain ⟨y,hy⟩ := (frac_zero J (show 0 < (2:ℕ)^r by positivity) (h.lattice x)).mp
      (congrArg Subtype.val t.symm)
    refine ⟨B.repr y i,?_⟩
    rw [← hy,map_nsmul,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (unit_cm R ne).mul_left_inj.mp
  rw [zero_mul]
  exact congrArg Subtype.val e

theorem add_value (g : Sends I J d) (t : Sends I J (c+d)) :
    t.induced = h.induced + g.induced := by
  ext x
  change t.quotient x.val = h.quotient x.val + g.quotient x.val
  obtain ⟨z,e⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
  rw [← show residue I z = _ from e,value,value,value,add_mul];rfl

theorem smul_value (m : ℤ) : (h.zsmul m).induced = m • h.induced := by
  ext x
  change (h.zsmul m).quotient x.val = m • h.quotient x.val
  obtain ⟨z,e⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
  rw [← show residue I z = _ from e,value,value,smul_mul_assoc];rfl

def Realizes (I J : Pairs p a b) (c : CM p a b) (f : A I →+ A J) :=
  ∃ t : Sends I J c, t.induced = f

theorem linear (R : Regular p a b) (u : Fin 4 → ℤ) :
    Realizes I J (valueZ R u * c)
      (∑ i : Fin 4, u i • ((root J i.val).comp h).induced) := by
  unfold valueZ
  simp only [powers_eq]
  generalize (Finset.univ : Finset (Fin 4)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,zero_mul]
    have h0 : Sends I J 0 := fun x => by rw [zero_mul];exact J.1.ideal.zero_mem
    refine ⟨h0,?_⟩
    ext x
    obtain ⟨z,e⟩ := Submodule.Quotient.mk_surjective (I.1.ideal.restrictScalars ℤ) x.val
    change h0.quotient x.val = 0
    rw [← show residue I z = _ from e,value,zero_mul];rfl
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_mul,smul_mul_assoc,← hg]
    let f := (root J i.val).comp h
    rw [← f.smul_value]
    exact ⟨fun x => by rw [add_mul];exact J.1.ideal.add_mem (f.zsmul (u i) x) (g x),
      add_value _ _ _⟩

end Sends
end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.Sends.linear
