module

public import BitGenusCMGridFaithful
public import BitGenusCMFiveMaps
public import BitGenusCMRich

@[expose] public section

/-! Recover a rational scalar from the five-map criterion. -/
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
open BitGenusCM.CM
namespace Sends

def family (h : Sends I J c) (α : A I →+ A J) : Fin 5 → A I →+ A J :=
  Fin.cons α (fun i : Fin 4 => ((root J i.val).comp h).induced)

variable (R : Regular p a b) (odd : Odd p)
variable (h : Sends I J c) (α : A I →+ A J)

theorem expansion (u : Fin 5 → ℤ) :
    ∃ t : Sends I J (valueZ R (fun i => u i.succ) * c),
      lin (h.family α) u = u 0 • α + t.induced := by
  obtain ⟨t,e⟩ := h.linear R (fun i => u i.succ)
  refine ⟨t,?_⟩
  rw [e,lin,combine,Fin.sum_univ_succ]
  simp only [family,Fin.cons_zero,Fin.cons_succ]

include R in
theorem linear_power {n : ℕ} (pwr : ∀ z, α ((F I)^[n] z) = (F J)^[n] (α z))
    (v : Fin 5 → ℤ) (x : A I) :
    lin (h.family α) v ((F I)^[n] x) = (F J)^[n] (lin (h.family α) v x) := by
  obtain ⟨t,e⟩ := h.expansion R α v
  rw [e,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    AddMonoidHom.smul_apply,pwr,t.power]
  exact ((map_add (actionPower J n) (v 0 • α x) (t.induced x)).trans
    (congrArg (· + _) (map_zsmul (actionPower J n) _ _))).symm

def Rational (α : A I →+ A J) :=
  ∃ m : ℕ, 0 < m ∧ ∃ c, ∃ t : Sends I J c, t.induced = m • α

theorem of_multiple (z : ℤ) (nz : z ≠ 0) (e : h.induced = z • α) : Rational α := by
  refine ⟨z.natAbs,Int.natAbs_pos.mpr nz,?_⟩
  rw [← natCast_zsmul,Int.natCast_natAbs]
  rcases le_total 0 z with l|l
  · rw [abs_of_nonneg l]
    exact ⟨c,h,e⟩
  rw [abs_of_nonpos l,neg_smul,← e]
  exact ⟨_,h.zsmul (-1),by rw [smul_value,neg_one_smul]⟩

include R odd in
theorem of_relation (nz : c ≠ 0) (r : ∃ u, u ≠ 0 ∧ lin (h.family α) u = 0) :
    Rational α := by
  obtain ⟨u,ne,z⟩ := r
  obtain ⟨t,e⟩ := h.expansion R α u
  rw [e] at z
  have a : u 0 ≠ 0 := by
    intro b
    rw [b,zero_zsmul,zero_add] at z
    have g := t.faithful R odd z
    have q : (fun i : Fin 4 => u i.succ) = 0 := by
      apply valueZ_inj (R := R)
      apply (unit_cm R nz).mul_left_inj.mp
      rw [g];simp [valueZ]
    apply ne
    funext i
    cases i using Fin.cases with
    | zero => exact b
    | succ j => exact congrFun q j
  apply t.of_multiple α (-(u 0)) (neg_ne_zero.mpr a)
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right z
end Sends
end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.Sends.of_relation
