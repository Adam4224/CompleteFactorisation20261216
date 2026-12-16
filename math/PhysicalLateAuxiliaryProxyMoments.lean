module

public import PhysicalLateAuxiliaryScalarBad
public import Mathlib.Data.Nat.Size
public import PhysicalLateAuxiliaryScalarTypical
public import PhysicalLateAuxiliaryProxyCap
public import PhysicalLateAuxiliaryMissing
public import AuxiliaryProxyConcentration

@[expose] public section

/-! Astra 6.2. Growing-order moments of the sum of the actual limiting-row scalar projections on the bounded root-conditioned coefficient tape. -/
noncomputable section
namespace PhysicalLateAuxiliaryProxyMoments
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open LateAuxiliarySchedule LateAuxiliaryWindow
open OriginalMainCalibration OriginalUniformSignedScales
open PhysicalPointTest
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open AuxiliaryCompletedLaw (expectation observed)
open OriginalMainProxyConcentration (order error cap)
open scoped Classical BigOperators Topology
set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

def density {e : ℕ} (idx N q Q r : ℕ) (o : Request e) (v : ℕ×ℕ) :=
  ref o ⌊AuxiliaryPointDensity.radius (du idx) N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs

theorem field (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {idx : ℕ} (late : 12≤ idx) {R : Row} (row : R∈table idx)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q r : ℕ) [NeZero q],n+2=fieldDegree idx N → 0<p →
    (q=1 ∨ q.Prime ∧ baseCut idx N≤q) → LateAuxiliaryDensity.requests idx R N q p →
    Q∈fieldPrimes (fieldHeight idx N) → r∈offsets (fieldHeight idx N) →
    ∀(B₂ : Polynomial (ZMod 2)) (base : FifthIncomingPublic.BaseFamily N n (fieldHeight idx N) B₂),
    ∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
    ∀o : Mode (parentExp idx R N) (exponent idx R N) ω ω0,∀k≤order N,
    let S := AuxiliaryTaggedPoints.points q p (baseCut idx N) (fieldHeight idx N)
      (widthAt idx R N) Q r s
    let f := base.form Q r
    let δ := fun v=>density idx N q Q r o.ask v
    let h := fun v : ℕ×ℕ=>(FifthSourceUnit.step Q r v).natAbs
    let X := fun v : ℕ×ℕ=>AuxiliaryPointDensity.radius (du idx) N q Q r v
    let A := fun v=>observed (fun c=>
      PhysicalLateAuxiliaryScalarTypical.proxy idx N (h v) o.ask (X v) (FifthChildPointCase.value q Q r f v c))
    S.Nonempty → 0<mass (Q:=Q) (r:=r) N f s ∧ 0<(∑v∈S,δ v) ∧
    expectation (Q:=Q) (r:=r) N f s (fun c=>|(∑v∈S,A v c)/(∑v∈S,δ v)-1|^k)≤3*(error N)^k := by
  have bp:=(LateAuxiliaryDensity.scalePos late R).1
  filter_upwards [PhysicalLateAuxiliaryScalarTypical.arithmetic rh grh late row ω ω0,PhysicalLateAuxiliaryScalarBad.original late row,
    PhysicalLateAuxiliaryMissing.missingSmall late,PhysicalLateAuxiliaryProxyCap.point rh late row ω ω0,
    PhysicalLateAuxiliaryCalibration.bandFloor rh grh late row 0 ω 1 (by norm_num) ω0 (by norm_num),
    PhysicalLateAuxiliarySpectrum.priced late row,PhysicalLateAuxiliaryScaleBounds.actual late row,LateAuxiliaryDensity.requestCaps late row,
    OriginalMainProxyConcentration.reserve,OriginalMainProxyRadial.sizePrice,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,Ltop.eventually_ge_atTop 16,
    (AuxiliaryRationalReference.alphTop mainD (base idx) (by norm_num [mainD]) bp).eventually_gt_atTop 2,
    geometry] with N typical bad missing clips floor spec scales caps reserve size jp L16 qmin geo
  intro n q p Q r inst deg pp kind req hQ hr B₂ base s adm o k km S f δ h X A Sn
  let M := fieldHeight idx N
  let V := widthAt idx R N
  let y := baseCut idx N
  let F := expectation (Q:=Q) (r:=r) N f s
  have qp := NeZero.pos q
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have mPrice := missing n q Q r deg qY qKind f s adm
  have nonempty := Sn
  obtain ⟨v₀,vS⟩ := Sn
  have mp := (bad n q p Q r deg pp kind req hQ hr B₂ base s adm v₀ vS).1
  obtain ⟨cap1,paid⟩ := reserve k km
  have site (v : ℕ×ℕ) (vm : v∈S) :
      0<δ v ∧ F (fun x=>|A v x/δ v-1|^k)≤3*(error N)^k := by
    let t := (v.1:ℝ)/v.2
    have vd : PointData q (max y p) M V Q r s v := by
      with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr vm)
    have hp : 0<h v := Int.natAbs_pos.mpr (stepPositive vd).ne'
    have hL := AuxiliaryOriginalPair.stepLower vd
    have hV := stepBound vd
    have hN := hV.trans scales.2.2.2.2.2.2.2
    have bU := denominatorLe vd.denominator
    have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vd
    have t1' : t≤1 := t1.trans (by norm_num)
    have X0 : 0≤X v := by dsimp only [X,AuxiliaryPointDensity.radius,AuxiliaryPrintedEndpoint.outer];positivity
    have dL := (floor q (h v) v.2 t (X v) o qp qY hp hL hV bL bU t0 t1'
      (by simpa only [rpow_zero,mul_one] using! div_le_self X0 (by norm_num : (1:ℝ)≤2)) le_rfl).2
    have δp : 0<δ v := (exp_pos _).trans_le dL
    have K1 : (1:ℝ)≤8*(V:ℝ)^2 := by
      have z : (1:ℝ)≤(V:ℝ)^2 := one_le_pow₀ (n := _) (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)))
      linarith only [z]
    let P := PhysicalProgressionMargin.parent (test o.ask)
    have spectral := spec q p P Q r qp pp o.spectralParent.1 qY
      (o.spectralParent.2.trans scales.2.2.2.2.1) hQ hr s v vm 1 zero_lt_one K1
    rw [mul_one] at spectral
    have poly : 2*((h v).size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
      have hh : ((h v).size:ℝ)≤exp (3*L N) := (Nat.cast_le.mpr (Nat.size_le_size hN)).trans size
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (exp_pos _).le).trans
      rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add,exp_le_exp]
      have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith only [lg,L16]
    let badm := fun c=>OriginalMainScalarBad.test N (h v) (X v) (FifthChildPointCase.value q Q r f v c)
    let E := fun x : Option (Fin (n+2)→ℤ)=>x.elim 1 badm
    have bd := (bad n q p Q r deg pp kind req hQ hr B₂ base s adm v vm).2
    change finite (Q:=Q) (r:=r) N f s badm≤_ at bd
    have exPrice : F E≤2*(53*exp (-OriginalMainScalarBad.rate N)) := by
      dsimp only [F,expectation,E,Option.elim,mul_one]
      linarith only [bd,mPrice,(exp_pos (-OriginalMainScalarBad.rate N)).le]
    have per (x : Option (Fin (n+2)→ℤ)) : |A v x/δ v-1|^k≤(error N)^k+(cap N)^k*E x := by
      cases x with
      | none =>
        change |0/δ v-1|^k≤_+_*1
        rw [zero_div,zero_sub,abs_neg,abs_one,one_pow,mul_one]
        have c := (show (1:ℝ)≤1+exp (9000*L N) by linarith only [(exp_pos (9000*L N)).le]).trans cap1
        exact (by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) c k : 1≤(cap N)^k).trans
          (le_add_of_nonneg_left (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
      | some c =>
        let m := FifthChildPointCase.value q Q r f v c
        change _≤_+(cap N)^k*OriginalMainScalarBad.test N (h v) (X v) m
        rw [OriginalMainProxyConcentration.badIndicator]
        by_cases ex : OriginalMainScalarTypical.bad N (h v) (X v) m
        · rw [if_pos ex,mul_one]
          have clip := (clips q (h v) v.2 t o qp qY hp hL hV bL bU t0 t1' m).2
          have H0 : 0≤A v (some c) := clip.1
          have hcap : A v (some c)≤exp (9000*L N)*δ v :=
            clip.2.2.trans (mul_le_mul_of_nonneg_right poly δp.le)
          have u0 := div_nonneg H0 δp.le
          have ub := (div_le_iff₀ δp).mpr hcap
          have cabs : |A v (some c)/δ v-1|≤cap N := abs_le.mpr (by
            have u := exp_pos (9000*L N)
            constructor <;> linarith only [u0,ub,cap1,u.le])
          exact (pow_le_pow_left₀ (abs_nonneg _) cabs k).trans
            (le_add_of_nonneg_left (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
        · rw [if_neg ex,mul_zero,add_zero]
          have b := typical q (h v) v.2 t o qp qY hp hL hV bL bU t0 t1' spectral m ex
          change |A v (some c)-δ v|≤error N*δ v at b
          have near : |A v (some c)/δ v-1|≤error N := by
            rw [show A v (some c)/δ v-1=(A v (some c)-δ v)/δ v by field_simp [δp.ne'],abs_div,abs_of_pos δp]
            exact (div_le_iff₀ δp).mpr b
          exact pow_le_pow_left₀ (abs_nonneg _) near k
    have tr := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) jp f s mp per
    rw [AuxiliaryCompletedLaw.add,AuxiliaryCompletedLaw.constant,AuxiliaryCompletedLaw.scale] at tr
    have h := (mul_le_mul_of_nonneg_left exPrice (pow_nonneg (exp_pos (9001*L N)).le k)).trans
      ((mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ)≤2)).trans_eq' (by unfold cap;ring))
    change (cap N)^k*F E≤2*(error N)^k at h
    exact ⟨δp,tr.trans (by change (error N)^k+(cap N)^k*F E≤3*(error N)^k;linarith only [h])⟩
  refine ⟨mp,sum_pos (fun v vm=>(site v vm).1) nonempty,?_⟩
  exact AuxiliaryCompletedLaw.jensen f s jp mp S δ A k (3*(error N)^k)
    (fun v vm=>(site v vm).1) nonempty (fun v vm=>(site v vm).2)

end PhysicalLateAuxiliaryProxyMoments
#print axioms PhysicalLateAuxiliaryProxyMoments.field
