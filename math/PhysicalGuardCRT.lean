module

public import RootConditionedSetupResidue
public import Batteries.Tactic.OpenPrivate
public import ResidueVectorMass
import all RootConditionedSetupResidue

@[expose] public section

/-! Astra 6.2. Splitting a Gaussian coefficient residue into its exact
coprime CRT fibres, including when the new modulus exceeds the width. -/
noncomputable section
namespace PhysicalGuardCRT
open Finset RootLikelihood GaussianFibres BoundedGaussian
open private wide from RootConditionedSetupResidue
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
variable {m p : ℕ} (cop : m.Coprime p)

def lift (a : ZMod m) (b : ZMod p) : ZMod (m*p) := (ZMod.chineseRemainder cop).symm (a,b)

theorem spec (z : ℤ) (a : ZMod m) (b : ZMod p) :
    (z : ZMod (m*p))=lift cop a b ↔ (z : ZMod m)=a ∧ (z : ZMod p)=b := by
  rw [lift,EquivLike.apply_eq_iff_eq (ZMod.chineseRemainder cop) |>.symm]
  simp only [RingEquiv.apply_symm_apply,map_intCast,Prod.mk.injEq]
  change (((z:ZMod m),(z:ZMod p))=(a,b)) ↔ _
  simp only [Prod.mk.injEq]

def entry (σ : ℝ) {k : ℕ} (v : ZMod k) (z : ℤ) := if (z : ZMod k)=v then gaussian σ z else 0

theorem entry_sum {k : ℕ} (v : ZMod k) (σ : ℝ) : ∑'z : ℤ,entry σ v z=part σ v := by
  let Z: Set ℤ := {z : ℤ | (z:ZMod k)=v}
  refine Eq.trans (tsum_congr (g:=Z.indicator (fun z : ℤ=>gaussian σ z)) ?_) (tsum_subtype Z _).symm
  intro z
  by_cases h : (z:ZMod k)=v <;> simp [entry,Set.indicator,Z,h]

theorem entry_summable {σ : ℝ} (sp : 1≤σ) {k : ℕ} (v : ZMod k) : Summable (entry σ v) := by
  apply Summable.of_nonneg_of_le _ _ (summableGaussian sp)
  · intro z;unfold entry;split <;> first | exact (Real.exp_pos _).le | exact le_rfl
  · intro z;unfold entry;split <;> first | exact le_rfl | exact (Real.exp_pos _).le

theorem marginal [NeZero p] {σ : ℝ} (sp : 1≤σ) (a : ZMod m) :
    ∑ b : ZMod p,part σ (lift cop a b)=part σ a := by
  have one (z : ℤ) : ∑ b : ZMod p,entry σ (lift cop a b) z=entry σ a z := by
    simp only [entry,spec]
    by_cases h : (z:ZMod m)=a
    · simp [h,eq_comm]
    · simp [h]
  have swap (s : Finset (ZMod p)) :
      ∑b∈s,∑'z : ℤ,entry σ (lift cop a b) z=∑'z : ℤ,∑b∈s,entry σ (lift cop a b) z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s fresh ih =>
      simp only [sum_insert fresh]
      rw [ih,(entry_summable sp _).tsum_add (summable_sum (s:=s) (fun t _=>entry_summable sp _))]
  simp_rw [←entry_sum (lift cop a _) σ]
  rw [swap,tsum_congr one,entry_sum]

theorem weighted (m0 : 0<m) (p0 : 0<p) {σ : ℝ} (ms : (m:ℝ)≤σ)
    (a : ZMod m) (b : ZMod p) :
    part σ (lift cop a b)≤(6*(1/(p:ℝ)+(m:ℝ)/σ))*part σ a := by
  have mp : 0<(m:ℝ) := by exact_mod_cast m0
  have pos : 0<part σ a := (div_pos (div_pos (mp.trans_le ms) mp) (by norm_num : (0:ℝ)<3)).trans_le
    (wide m0 ms a).1
  exact (div_le_iff₀ pos).mp (RootConditionedSetupResidue.conditional m0 p0 ms a (lift cop a b))
end PhysicalGuardCRT
