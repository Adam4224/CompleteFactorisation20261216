module

public import LateAuxiliaryDenominator

@[expose] public section

/-! Astra 6.2. The deterministic global reference in the weighted
rational projection, with the exact totient and prescribed tag deletions. -/
noncomputable section
namespace LateAuxiliaryProjectionReference
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryOuterComparison LateAuxiliaryDenominator AuxiliaryTaggedPopulation
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped Topology Classical BigOperators

set_option maxHeartbeats 7000000
set_option maxRecDepth 17000

def weightedReference {j : ℕ} {r : Row} {N : ℕ} (q p : ℕ)
    (ask : Request (exponent j r N)) :=
  ((tagNumerators q (baseCut j N) (fieldHeight j N) (widthAt j r N) p).card:ℝ)*
    (∑ b∈keptDen (widthAt j r N) q p,denominator j r N q b ask)/
      ((q.totient:ℝ)*(fieldHeight j N:ℝ))

theorem component (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p → ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      exp (reserve j*H N)≤weightedReference q p o.ask := by
  have dp := (scalePos late r).2.1
  filter_upwards [LateAuxiliaryDenominator.component rh grh late row ω ω0,
    rational rh late row 1 zero_lt_one,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0] with N each pop Mpos
  intro q p pp cond req o
  let M := fieldHeight j N
  let V := widthAt j r N
  let U := tagNumerators q (baseCut j N) M V p
  let B := keptDen V q p
  let c := fun b=>denominator j r N q b o.ask
  let m := LateAuxiliaryDensity.reference j r N q p
  let E := exp (reserve j*H N)
  have qp : 0<q := cond.elim (fun e=>e ▸ (by decide)) (fun t=>t.1.pos)
  have qpR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have MpR : 0<(M:ℝ) := Nat.cast_pos.mpr Mpos
  have mform : m=(U.card:ℝ)*(B.card:ℝ)/((q:ℝ)*(M:ℝ)) := rfl
  have mp : 0<m := (exp_pos _).trans_le (pop q p pp cond req)
  have Bp : 0<(B.card:ℝ) := by
    by_contra! no
    have e : (B.card:ℝ)=0 := le_antisymm no (Nat.cast_nonneg _)
    rw [mform,e,mul_zero,zero_div] at mp
    exact lt_irrefl 0 mp
  have msum : (B.card:ℝ)*E≤m*(∑b∈B,c b) := by
    calc
      (B.card:ℝ)*E = ∑ _b∈B,E := by simp
      _ ≤ ∑ b∈B,m*c b := by
        apply sum_le_sum
        intro b bm
        have vb : b∈childDenominators V := mem_of_mem_erase (mem_of_mem_erase bm)
        have low : (V:ℝ)/2≤b := by
          have t := (denominatorData vb).2.1
          have hb : V≤2*b := by omega
          apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
          exact_mod_cast (show V≤b*2 by omega)
        exact each q p pp cond req b low (denominatorLe vb) o
      _ = _ := (mul_sum _ _ _).symm
  have mid : E≤(U.card:ℝ)*(∑b∈B,c b)/((q:ℝ)*(M:ℝ)) := by
    apply (mul_le_mul_iff_right₀ Bp).mp
    calc
      (B.card:ℝ)*E≤m*(∑b∈B,c b) := msum
      _ = _ := by rw [mform];ring
  have tot0 : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have num0 : 0≤(U.card:ℝ)*(∑b∈B,c b) := by
    have k := (le_div_iff₀ (mul_pos qpR MpR)).mp mid
    exact (mul_pos (exp_pos _) (mul_pos qpR MpR)).le.trans k
  have dec : (q.totient:ℝ)*(M:ℝ)≤(q:ℝ)*(M:ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) MpR.le
  exact mid.trans (div_le_div_of_nonneg_left num0 (mul_pos tot0 MpR) dec)

end LateAuxiliaryProjectionReference
#print axioms LateAuxiliaryProjectionReference.component
