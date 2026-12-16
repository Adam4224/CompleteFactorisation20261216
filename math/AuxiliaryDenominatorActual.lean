module

public import AuxiliaryDenominatorBand

@[expose] public section

/-! Astra 6.2. The denominator-dependent limit and reference variation on
the actual auxiliary rational population, including its tagged source. -/

noncomputable section
namespace AuxiliaryDenominatorActual
open Filter Real Finset IntegerInputScales ActualFieldDegree FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryOuterReferences AuxiliaryTaggedPoints
open AuxiliaryTwentyReferences (requests requestCaps)
open OriginalMainCalibration (Mode)
open PhysicalPointTest FixedContentBand AuxiliaryDenominatorDensity AuxiliaryDenominatorBand
open SignedPhysicalScore (parents rate)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7200000
set_option maxRecDepth 17000

theorem deltaZero : Tendsto OriginalScalarScoreTypical.delta atTop (𝓝 0) := by
  have h := (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).inv_tendsto_atTop).div_const (16:ℝ)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [geometry] with N geo
  exact (congrArg (fun x : ℝ=>x/16) (Real.rpow_neg (zero_le_one.trans geo.1) _)).symm

private theorem weakMask {e : ℕ} (o : Request e) (X h : ℕ) : ref o X h≤ref o X 1 := by
  rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion]
  exact sum_le_sum_of_subset_of_nonneg (parentsSubset o h) (fun p pm _ =>
    mul_nonneg (parentRate o 1 p pm) (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

theorem siteSharp (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,∀v : Site (height d N) (alphabet d (value R.width) N),
      ∀o : Mode (parentExp R N) (exponent R N) ω ω0,
      0<q → q≤alphabet mainD 2048 N →
      |ref o.ask (radius N q v) v.h - denominator R N q v.b o.ask|≤
        ε*denominator R N q v.b o.ask := by
  filter_upwards [sharpParent rh row,mask rh grh row ω (ε/2) ω0 (half_pos ep),
    deltaZero.eventually (gt_mem_nhds (by linarith only [ep] : (0:ℝ)<ε/4)),geometry] with N
    sharp maskAt small geo
  intro q v o qp qc
  let X := radius N q v
  let E := ⌊edge R N q v.b⌋₊
  let δ := OriginalScalarScoreTypical.delta N
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num)
  have approx : |ref o.ask X v.h-ref o.ask E v.h|≤(2*δ)*ref o.ask E v.h := by
    rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion,
      ←sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p pm
    obtain ⟨pp,pc⟩ := o.parentBounds pm
    have t := sharp q p v qp qc pp pc
    change |dens (exponent R N) X p-dens (exponent R N) E p|≤_ at t
    rw [←mul_sub,abs_mul,abs_of_nonneg (parentRate o.ask v.h p pm)]
    exact (mul_le_mul_of_nonneg_left t (parentRate o.ask v.h p pm)).trans_eq (by ring)
  have w := weakMask o.ask E v.h
  have a := maskAt q v o qp qc
  change ref o.ask E 1-ref o.ask E v.h≤(ε/2)*ref o.ask E 1 at a
  have b := abs_sub_le (ref o.ask X v.h) (ref o.ask E v.h) (ref o.ask E 1)
  change |ref o.ask X v.h-ref o.ask E 1|≤ε*ref o.ask E 1
  rw [abs_of_nonpos (sub_nonpos.mpr w)] at b
  have k := (mul_le_mul_of_nonneg_left w (mul_nonneg (by norm_num) δ0)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small] : 2*δ≤ε/2) (refNonneg o.ask E 1))
  exact b.trans (by linarith only [approx,a,k])

theorem siteBounded (rh : RiemannHypothesis) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,∀v w : Site (height d N) (alphabet d (value R.width) N),
      ∀o : Mode (parentExp R N) (exponent R N) ω ω0,
      0<q → q≤alphabet mainD 2048 N →
      denominator R N q w.b o.ask≤exp (160*8192+1)*denominator R N q v.b o.ask := by
  filter_upwards [AuxiliaryOuterReferences.original rh row,scales row] with N price scales
  intro q v w o qp qc
  change ref o.ask ⌊edge R N q w.b⌋₊ 1≤exp (160*8192+1)*ref o.ask ⌊edge R N q v.b⌋₊ 1
  rw [OriginalMainProxyRadial.expansion,OriginalMainProxyRadial.expansion,mul_sum]
  apply sum_le_sum
  intro p pm
  obtain ⟨pp,pc⟩ := o.parentBounds pm
  have cp := pc.trans scales.2.2.2.2.1
  have k := price q p p (refSite v) (refSite w) qp qc pp cp pp cp (by omega) (by omega)
  rw [edgeSite,edgeSite] at k
  exact (mul_le_mul_of_nonneg_left k (parentRate o.ask 1 p pm)).trans_eq (by ring)

private theorem actualSite {R : Row} {N q p Q r : ℕ} (pp : 0<p)
    (hQ : Q∈fieldPrimes (height d N)) (hr : r∈offsets (height d N))
    (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈points q p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r s) :
    PointData q (max (alphabet mainD a N) p) (height d N) (alphabet d (value R.width) N) Q r s v := by
  with_reducible exact pointData s hQ hr (physicalWithTag s pp hQ hr hv)

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests R N q p →
      ∀ o : Mode (parentExp R N) (exponent R N) ω ω0,
      ∀Q∈fieldPrimes (height d N),∀r∈offsets (height d N),∀s : ZMod q,
      ∀v∈points q p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r s,
      |AuxiliaryLocalCount.density N q Q r o.ask v-denominator R N q v.2 o.ask|≤
        ε*denominator R N q v.2 o.ask := by
  filter_upwards [siteSharp rh grh row ω ε ω0 ep,requestCaps row] with N sharp caps
  intro q p qp pp req o Q Qm r rm s v vm
  let site := AuxiliaryEnvelopeAtPoint.site (actualSite (R:=R) pp Qm rm s vm)
  exact sharp q site o qp (caps q p qp pp req).2.1

theorem bounded (rh : RiemannHypothesis) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p → requests R N q p →
      ∀ o : Mode (parentExp R N) (exponent R N) ω ω0,
      let M := height d N
      let V := alphabet d (value R.width) N
      let y := alphabet mainD a N
      ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,∀v∈points q p y M V Q r s,
      ∀Q'∈fieldPrimes M,∀r'∈offsets M,∀s' : ZMod q,∀w∈points q p y M V Q' r' s',
      denominator R N q w.2 o.ask≤exp (160*8192+1)*denominator R N q v.2 o.ask := by
  filter_upwards [siteBounded rh row ω ω0,requestCaps row] with N compare caps
  intro q p qp pp req o M V y Q Qm r rm s v vm Q' Qm' r' rm' s' w wm
  let i := AuxiliaryEnvelopeAtPoint.site (actualSite (R:=R) pp Qm rm s vm)
  let j := AuxiliaryEnvelopeAtPoint.site (actualSite (R:=R) pp Qm' rm' s' wm)
  exact compare q i j o qp (caps q p qp pp req).2.1

end AuxiliaryDenominatorActual

#print axioms AuxiliaryDenominatorActual.actual
#print axioms AuxiliaryDenominatorActual.bounded
