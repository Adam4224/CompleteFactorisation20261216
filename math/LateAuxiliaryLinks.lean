module

public import LateAuxiliaryWindow
public import LateAuxiliaryGrid
public import AuxiliaryActualIncidence

@[expose] public section

/-! Astra 6.2. Recursion copies each intermediate cutoff from the same
field and uses the stored main cutoff only at the terminal clamp. The
auxiliary moduli stay below the rational field-prime range. -/
noncomputable section
namespace LateAuxiliaryLinks
open Filter Real Finset IntegerInputScales
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow AuxiliaryPrintedScales FifthIncoming
open FifthOwnRationalPopulation (workScale workTop)
open scoped Topology

set_option maxHeartbeats 5800000
set_option maxRecDepth 13500

def Linked (j N : ℕ) : Row → List Row → Prop
  | _, [] => True
  | prev, r::tail => parentAt j r N=childAt j prev N ∧ r.source=false ∧ Linked j N r tail

private theorem links {j N : ℕ} (n : ℕ) (prev : Row) :
    Linked j N prev (innerRows j n prev.child) := by
  induction n generalizing prev with
  | zero => trivial
  | succ k ih =>
    rw [innerRows]
    split
    · trivial
    · rename_i h
      have a : prev.child≠base j := fun e=>h (e ▸ le_rfl)
      constructor
      · simp [parentAt,childAt,a]
      · constructor
        · rfl
        · exact ih ⟨prev.child,innerWidth j prev.child,innerChild j prev.child,false⟩

theorem copies (j N : ℕ) : Linked j N (first j) (table j).tail := by
  exact links ((j+1)^2-1) (first j)

theorem modulusBelowField {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,4*alphabet mainD 2048 N<fieldHeight j N := by
  have d0 := (scalePos late (first j)).2.1
  have c0 : 0<1/du j := one_div_pos.mpr d0
  have cut := AuxiliaryCroppedDensity.cutoffWork mainD 2048 (by norm_num [mainD]) (by norm_num)
  have dc : Tendsto (fun N : ℕ => log 4/workScale N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using workTop.inv_tendsto_atTop.const_mul (log 4)
  have s := dc.add cut
  rw [add_zero] at s
  have h := (physicalFamily late).2.1
  filter_upwards [s.eventually_lt h c0,workTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop (du j) d0).eventually_gt_atTop 0] with N bound wp Mp
  have alp : (0:ℝ)<(alphabet mainD 2048 N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have p0 : 0<(fieldHeight j N:ℝ) := Nat.cast_pos.mpr Mp
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (log_lt_log_iff (mul_pos (by norm_num) alp) p0).mp
  rw [log_mul (by norm_num) alp.ne']
  apply (div_lt_div_iff_of_pos_right wp).mp
  rwa [add_div]

theorem distinctModuli {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests j r N q p →
      ∀Q∈fieldPrimes (fieldHeight j N),q<Q ∧ p<Q := by
  filter_upwards [requestCaps late row,modulusBelowField late] with N caps gap
  intro q p qp pp req Q hQ
  have h := (fieldPrimeData hQ).2.1
  have C : alphabet mainD 2048 N<Q := by omega
  obtain ⟨_,qc,pc⟩ := caps q p qp pp req
  exact ⟨qc.trans_lt C,pc.trans_lt C⟩

theorem equalTagEmpty {j N q Q a : ℕ} (r : Row) [Fact q.Prime] (s : ZMod q)
    (ad : FifthIncoming.admissible q Q a s) :
    AuxiliaryTaggedPoints.points q q (baseCut j N) (fieldHeight j N) (widthAt j r N) Q a s = ∅ :=
  AuxiliaryActualIncidence.dividingTagEmpty s ad (dvd_refl q)

end LateAuxiliaryLinks
#print axioms LateAuxiliaryLinks.copies
#print axioms LateAuxiliaryLinks.distinctModuli
#print axioms LateAuxiliaryLinks.equalTagEmpty
