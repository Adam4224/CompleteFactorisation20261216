module

public import LateAuxiliaryThinGrid

@[expose] public section

/-! Astra 6.2. The actual late physical densities price the complete
thin-pair count using the same deterministic projection reference. -/
noncomputable section
namespace LateAuxiliaryWeightedThin
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryOuterComparison LateAuxiliaryDenominator LateAuxiliaryProjectionReference
open LateAuxiliaryWeight AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open AuxiliaryTaggedPopulation (keptDen)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (mesh)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 7900000
set_option maxRecDepth 18000

def capFactor : ℝ := exp (160*8192+1)

def meanDensity {j : ℕ} {r : Row} {N : ℕ} (q p : ℕ) (ask : Request (exponent j r N)) : ℝ :=
  let B := keptDen (widthAt j r N) q p
  (∑ b∈B,denominator j r N q b ask)/(B.card:ℝ)

theorem meanPrice {j : ℕ} {r : Row} {N q p : ℕ} (qp : 0<q) (Mp : 0<fieldHeight j N)
    (Bpos : 0<(keptDen (widthAt j r N) q p).card) (ask : Request (exponent j r N)) :
    reference j r N q p*meanDensity q p ask≤weightedReference q p ask := by
  let M := fieldHeight j N
  let V := widthAt j r N
  let U := tagNumerators q (baseCut j N) M V p
  let B := keptDen V q p
  let c := fun b=>denominator j r N q b ask
  have QR : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have MR : (0:ℝ)<M := Nat.cast_pos.mpr Mp
  have qφ : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  have bR : (0:ℝ)<B.card := Nat.cast_pos.mpr Bpos
  change ((U.card:ℝ)*(B.card:ℝ)/((q:ℝ)*(M:ℝ)))*((∑b∈B,c b)/(B.card:ℝ))≤
    (U.card:ℝ)*(∑b∈B,c b)/((q.totient:ℝ)*(M:ℝ))
  have e : ((U.card:ℝ)*(B.card:ℝ)/((q:ℝ)*(M:ℝ)))*((∑b∈B,c b)/(B.card:ℝ))=
      (U.card:ℝ)*(∑b∈B,c b)/((q:ℝ)*(M:ℝ)) := by field_simp [bR.ne',QR.ne',MR.ne'] <;> ring
  rw [e]
  have nn : 0≤(U.card:ℝ)*(∑b∈B,c b) :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun b _=>refNonneg ask _ _))
  exact div_le_div_of_nonneg_left nn (mul_pos qφ MR)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) MR.le)

theorem pointCap (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) →
      requests j r N q p → ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      let μ := meanDensity q p o.ask
      0≤μ ∧ reference j r N q p*μ≤weightedReference q p o.ask ∧
      ∀Q∈fieldPrimes M,∀a∈offsets M,∀s : ZMod q,∀v∈AuxiliaryTaggedPoints.points q p y M V Q a s,
      0≤actualDensity q Q a o.ask v ∧ actualDensity q Q a o.ask v≤(2*capFactor)*μ := by
  have dp := (scalePos late r).2.1
  filter_upwards [LateAuxiliaryDenominator.actual rh grh late row ω 1 ω0 zero_lt_one,
    LateAuxiliaryDenominator.siteBounded rh late row ω ω0,requestCaps late row,
    LateAuxiliaryWeightedProjection.mLower rh late row,
    (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0] with N sharp comp caps pop Mp
  intro q p pp cond req o M V y μ
  let B := keptDen V q p
  let U := tagNumerators q y M V p
  let c := fun b=>denominator j r N q b o.ask
  have q0 := cond.elim (fun e=>e ▸ (by decide : 0<1)) (fun h=>h.1.pos)
  have mpos := (exp_pos _).trans_le (pop q p pp cond req)
  have Bp : 0<B.card := by
    by_contra! bad
    have z : B.card=0 := Nat.eq_zero_of_le_zero bad
    change 0<(U.card:ℝ)*(B.card:ℝ)/((q:ℝ)*(M:ℝ)) at mpos
    rw [z,Nat.cast_zero,mul_zero,zero_div] at mpos
    exact lt_irrefl _ mpos
  have BpR : 0<(B.card:ℝ) := Nat.cast_pos.mpr Bp
  have μ0 : 0≤μ := div_nonneg (sum_nonneg (fun b _=>refNonneg o.ask _ _)) BpR.le
  refine ⟨μ0,meanPrice q0 Mp Bp o.ask,?_⟩
  intro Q hQ a ha s v hv
  let u := pointSite (j:=j) (r:=r) pp hQ ha s hv
  have co := (caps q p q0 pp req).2.1
  have qv := sharp q p q0 pp req o Q hQ a ha s v hv
  have Vp : 0<V := Nat.pow_pos (by decide)
  have per (b : ℕ) (bm : b∈B) : c v.2≤capFactor*c b := by
    have bd : b∈childDenominators V := mem_of_mem_erase (mem_of_mem_erase bm)
    have lo : (V:ℝ)/2≤b := by
      have h := (denominatorData bd).2.1
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show V≤b*2 by omega)
    let t : BoxSite j r N := ⟨M*V,b,0,Nat.mul_pos Mp Vp,
      (div_le_self (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg V)) (by norm_num : (1:ℝ)≤8)).trans_eq
        (Nat.cast_mul _ _).symm,le_rfl,lo,denominatorLe bd,le_rfl,zero_le_one⟩
    exact comp q t u o q0 co
  have dcap : c v.2≤capFactor*μ := by
    have sm := sum_le_sum (s:=B) per
    simp only [sum_const,nsmul_eq_mul,←mul_sum] at sm
    change c v.2≤capFactor*((∑b∈B,c b)/(B.card:ℝ))
    rw [←mul_div_assoc]
    exact (le_div_iff₀ BpR).mpr (by simpa only [mul_comm (c v.2)] using sm)
  refine ⟨refNonneg o.ask _ _,?_⟩
  have pay := le_abs_self (actualDensity q Q a o.ask v-c v.2)
  change |actualDensity q Q a o.ask v-c v.2|≤1*c v.2 at qv
  have dq : actualDensity q Q a o.ask v≤2*c v.2 := by linarith only [pay,qv]
  exact dq.trans ((mul_le_mul_of_nonneg_left dcap (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

def closeWeight {j : ℕ} {r : Row} {N : ℕ} (q p Q : ℕ) (ask : Request (exponent j r N))
    (t : ℕ×ZMod q) : ℝ :=
  let P := AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) (widthAt j r N) Q t.1 t.2
  ∑ z∈FifthOwnFieldCount.closePairs N P,actualDensity q Q t.1 ask z.1*actualDensity q Q t.1 ask z.2

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      avg q (fieldHeight j N) (fun Q t=>closeWeight q p Q o.ask t)≤
        52*capFactor^2*LateAuxiliaryThinGrid.cellConstant*(weightedReference q p o.ask)^2/(mesh N:ℝ) := by
  filter_upwards [pointCap rh grh late row ω ω0,LateAuxiliaryThinGrid.prospective rh grh late row]
    with N points thin
  intro q p inst pp pc cond req o
  let M := fieldHeight j N
  let V := widthAt j r N
  let y := baseCut j N
  let d := meanDensity q p o.ask
  let c := (2*capFactor)*d
  let m := reference j r N q p
  have hp : 0≤capFactor := (exp_pos _).le
  obtain ⟨s0,mean,site⟩ := points q p pp cond req o
  have c0 : 0≤c := mul_nonneg (mul_nonneg (by norm_num) hp) s0
  have bound (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      closeWeight q p Q o.ask t≤c^2*AuxiliaryClosePairs.count N q p y M V Q t := by
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    unfold closeWeight AuxiliaryClosePairs.count
    simp only [mul_comm (c^2),←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨_,xcap⟩ := site Q hQ t.1 hr t.2 z.1 x
    obtain ⟨y0,ycap⟩ := site Q hQ t.1 hr t.2 z.2 y
    rw [pow_two]
    exact mul_le_mul xcap ycap y0 c0
  have val :=
    avgMono (q:=q) (M:=M) (f:=fun Q t=>closeWeight q p Q o.ask t)
      (g:=fun Q t=>c^2*AuxiliaryClosePairs.count N q p y M V Q t) bound
  rw [avgScale] at val
  have qn := thin q p pp pc cond req
  have mq : 0≤m := by
    change 0≤reference j r N q p
    unfold reference AuxiliaryTaggedPopulation.reference
    positivity
  have s := pow_le_pow_left₀ (mul_nonneg mq s0) mean 2
  calc
    _ ≤ c^2*avg q M (AuxiliaryClosePairs.count N q p y M V) := val
    _ ≤ c^2*(13*LateAuxiliaryThinGrid.cellConstant*m^2/(mesh N:ℝ)) :=
      mul_le_mul_of_nonneg_left qn (sq_nonneg _)
    _ = 52*capFactor^2*LateAuxiliaryThinGrid.cellConstant*(m*d)^2/(mesh N:ℝ) := by dsimp only [c];ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left s (by unfold LateAuxiliaryThinGrid.cellConstant;positivity)) (Nat.cast_nonneg _)


theorem normalizedMarked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N →
      0<p → p.Coprime q → baseCut j N≤q → requests j r N q p →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
        (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      let M := fieldHeight j N
      let u := AuxiliaryActualRootLaw.sampler N large
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      markedMean u M f (fun Q a s _=>closeWeight q p Q o.ask (a,s))/mass≤
        1248*capFactor^2*LateAuxiliaryThinGrid.cellConstant*(weightedReference q p o.ask)^2/(mesh N:ℝ) := by
  filter_upwards [prospective rh grh late row ω ω0,requestCaps late row,
    LateAuxiliaryMarkNormalization.original rh late] with N thin caps mark
  intro n q p inst deg pp pc yq req large f o M u mass
  have qc := (caps q p inst.out.pos pp req).2.1
  have h := thin q p pp pc (Or.inr ⟨inst.out,yq⟩) req o
  have nn (Q : ℕ) (_hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (_ht : t∈labels q M Q) :
      0≤closeWeight q p Q o.ask t := by
    unfold closeWeight
    exact sum_nonneg (fun _ _=>mul_nonneg (refNonneg _ _ _) (refNonneg _ _ _))
  have w := (mark n q deg yq qc large f).2.2 (fun Q t=>closeWeight q p Q o.ask t) nn
  exact w.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤24)).trans_eq (by ring))


end LateAuxiliaryWeightedThin
#print axioms LateAuxiliaryWeightedThin.pointCap
#print axioms LateAuxiliaryWeightedThin.prospective



#print axioms LateAuxiliaryWeightedThin.normalizedMarked
