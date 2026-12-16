module

public import PrintedAuxiliaryDenominatorReference

@[expose] public section

/-! Astra 6.2. The original auxiliary residual envelope is paid by the
same deterministic denominator-specific reference as the rational projection. -/
noncomputable section
namespace PrintedAuxiliaryEnvelopePrice
open Filter Real Finset IntegerInputScales FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryDividedAnchors
open AuxiliarySignedScales AuxiliaryTaggedPopulation AuxiliaryDenominatorDensity
open OriginalMainCalibration (Mode)
open PhysicalPointTest PrintedAuxiliaryDenominatorReference
open scoped Classical Topology BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def factor : ℝ := 2*exp (160*8192+1)

theorem reference (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,[NeZero q] → 0<p → (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
      requests R N q p → ∀o : Mode (parentExp R N) (exponent R N) ω ω0,
      let m:=AuxiliaryTwentyReferences.ref R N q p
      let b:=AuxiliaryLocalCount.envelope R N q p o.ask
      0≤m*b ∧ m*b≤factor*weightedReference R N q p o.ask := by
  filter_upwards [AuxiliaryDenominatorActual.actual rh grh row ω 1 ω0 (by norm_num),
    AuxiliaryDenominatorActual.siteBounded rh row ω ω0,
    perDenominator rh grh row ω ω0,AuxiliaryActualBudget.trueReference rh row,requestCaps row,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0]
    with N sharp compare lower rational caps Mp
  intro q p _ pp cond req o m b
  let M := height d N
  let V := alphabet d (value R.width) N
  let U := tagNumerators q (alphabet mainD a N) M V p
  let S := keptDen V q p
  let C := fun v=>denominator R N q v o.ask
  have q0 := NeZero.pos q
  have m0 : 0<m := (exp_pos _).trans_le (rational q p pp cond req)
  have b0 : 0≤b := (div_pos (exp_pos _) m0).le.trans (AuxiliaryLocalCount.floor R N q p o.ask)
  have every (v : ℕ) (vm : v∈S) : b≤factor*C v := by
    have vD := mem_of_mem_erase (mem_of_mem_erase vm)
    have bLo (x : ℕ) (xd : x∈childDenominators V) : (V:ℝ)/2≤x := by
      have lo := (denominatorData xd).2.1
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show V≤x*2 by omega)
    let K:=exp (160*8192+1)
    have K1 : 1≤K:=one_le_exp_iff.mpr (by norm_num)
    have C0 : 0≤C v := refNonneg _ _ _
    apply Finset.max'_le
    intro t mem
    obtain e|pools := mem_insert.mp mem
    · rw [e]
      apply ((div_le_iff₀ m0).mpr ?_).trans (le_mul_of_one_le_left C0 (by unfold factor;linarith only [K1]))
      have L : exp ((1/10^9:ℝ)*H N)≤m*C v :=
        lower q p pp cond req v (bLo v vD) (denominatorLe vD) o
      exact L.trans_eq (mul_comm m (C v))
    · obtain ⟨Q,hQ,pool⟩ := mem_biUnion.mp pools
      obtain ⟨r,hr,pool⟩ := mem_biUnion.mp pool
      obtain ⟨s,_,pool⟩ := mem_biUnion.mp pool
      obtain ⟨z,hz,eq⟩ := mem_image.mp pool
      have zD : z.2∈childDenominators V := by
        exact (FifthChildAlgebra.pointData s hQ hr
          (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hz)).denominator
      have zz := sharp q p q0 pp req o Q hQ r hr s z hz
      rw [one_mul] at zz
      have coarse : AuxiliaryLocalCount.density N q Q r o.ask z≤2*C z.2 := by
        change |AuxiliaryLocalCount.density N q Q r o.ask z-C z.2|≤C z.2 at zz
        linarith only [zz,le_abs_self (AuxiliaryLocalCount.density N q Q r o.ask z-C z.2)]
      let i := boxSite R N v Mp (bLo v vD) (denominatorLe vD)
      let j := boxSite R N z.2 Mp (bLo z.2 zD) (denominatorLe zD)
      have comp : C z.2≤K*C v := compare q i j o q0 (caps q p q0 pp req).2.1
      rw [←eq]
      exact coarse.trans ((mul_le_mul_of_nonneg_left comp (by norm_num)).trans_eq (by unfold factor;ring))
  have summed : (S.card:ℝ)*b≤factor*(∑v∈S,C v) := by
    calc
      _ = ∑ _v∈S,b := by simp
      _ ≤ ∑ v∈S,factor*C v := sum_le_sum every
      _ = _ := (mul_sum _ _ _).symm
  have a0 : 0≤(U.card:ℝ) := Nat.cast_nonneg _
  have den0 : 0<((q:ℝ)*(M:ℝ)) := mul_pos (Nat.cast_pos.mpr q0) (Nat.cast_pos.mpr Mp)
  have den1 : 0<((q.totient:ℝ)*(M:ℝ)) := mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr q0)) (Nat.cast_pos.mpr Mp)
  have sc : 0≤∑v∈S,C v := sum_nonneg (fun _ _=>refNonneg _ _ _)
  have denle : (q.totient:ℝ)*(M:ℝ)≤(q:ℝ)*(M:ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (Nat.cast_nonneg _)
  refine ⟨mul_nonneg m0.le b0,?_⟩
  calc
    m*b = (U.card:ℝ)*((S.card:ℝ)*b)/((q:ℝ)*(M:ℝ)) := by
      change (U.card:ℝ)*(S.card:ℝ)/((q:ℝ)*(M:ℝ))*b=_
      ring
    _ ≤ (U.card:ℝ)*(factor*(∑v∈S,C v))/((q:ℝ)*(M:ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left summed a0) den0.le
    _ ≤ (U.card:ℝ)*(factor*(∑v∈S,C v))/((q.totient:ℝ)*(M:ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg a0 (mul_nonneg (by unfold factor;positivity) sc)) den1 denle
    _ = factor*weightedReference R N q p o.ask := by
      change (U.card:ℝ)*(factor*(∑v∈S,C v))/((q.totient:ℝ)*(M:ℝ))=
        factor*((U.card:ℝ)*(∑v∈S,C v)/((q.totient:ℝ)*(M:ℝ)))
      ring

end PrintedAuxiliaryEnvelopePrice
#print axioms PrintedAuxiliaryEnvelopePrice.reference
