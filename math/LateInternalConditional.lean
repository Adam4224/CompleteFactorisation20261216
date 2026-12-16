module

public import LateInternalSigned
public import LateInternalPositive
public import LateInternalProxyCap
public import LateInternalReferenceBudget
public import MainRoutedEarlyResidual
import all MainRoutedEarlyResidual

@[expose] public section

/-! Astra 6.2. Signed-square bound on one actual late source fibre, with the original discrete Gaussian tape, finite root and close pairs. -/
noncomputable section
namespace LateInternalConditional
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (mesh fieldHeight)


open FifthIncomingPublic (BaseFamily)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainDenominator
open LateInternalGeometry LateInternalProfile
open LateInternalReferenceBudget (ceiling)
open OriginalMainCalibration (Mode)
open FifthChildAlgebra (PointData)
open FifthChildPointCase (value)
open PhysicalPointTest (Request test ref)
open OriginalSignedRootTape (finiteMean finiteMass)
open MainFibreResidualSquare (powerPrice residualPrice)
open private capOne capTwo from MainRoutedEarlyResidual
open scoped Classical Topology BigOperators
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

def residualValue {n q Q r : ℕ} (k N e : ℕ) (o : Request (cut k N e)) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : ℝ:=
  OriginalMainRootedResidual.residual N (FifthSourceUnit.step Q r v).natAbs o
    (pointRadius k N q Q r v) (value q Q r f v c)

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N → ∀q : Incoming k N,q.val≤2^e₀ N →
    ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀base : BaseFamily N n (M N) B₂,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,admissible q.val Q r t →
    let f:=base.form Q r
    let σ:=sigma k N
    let b:=ceiling k N (e₀ N) q.val o.ask
    let S:=childBox q.val (y N) (M N) (width k N (e₀ N)) Q r t
    let E:=FifthChildRootLaw.event (Q:=Q) (r:=r) f t
    let F:=residualValue (q:=q.val) (Q:=Q) (r:=r) k N (e₀ N) o.ask f
    0<finiteMass N.size σ E ∧ (q.val:ℝ)*finiteMass N.size σ E≤3 ∧
    finiteMean N.size σ E (fun c=>(∑v∈S,F v c)^2)≤1+powerPrice N*b*(S.card:ℝ)+
      powerPrice N*b^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+MainFibreResidualSquare.residualPrice N*b^2*(S.card:ℝ)^2:=by
  filter_upwards [LateInternalSigned.original rh grh late e₀ fit ω ω0,
    LateInternalPositive.original rh grh late e₀ fit ω ω0,LateInternalProxyCap.point rh grh late e₀ fit ω ω0,
    LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,integers late,OriginalMainLocalCount.scalarPrices,
    OriginalMainVolumeBudget.published,NativeLateMainRootTape.finite late,fit,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,Dtop.eventually_ge_atTop 2,geometry] with N signed positive proxy scales bounds prices trim root eligibleAt large D2 geo
  intro n deg q qc o rough B₂ irr mon fd base Q hQ r hr t ad f σ b S E F
  let V:=width k N (e₀ N)
  let p:=powerPrice N
  let η:=MainFibreResidualSquare.residualPrice N
  let p₁:=(D N)^(300010:ℝ)
  let p₂:=(D N)^(17000:ℝ)
  let p₃:=(D N)^(600010:ℝ)
  let Y:=(fun (v : ℕ×ℕ) (x : Fin (n+2)→ℤ)=>(test o.ask).read (value q.val Q r f v x))
  let densityValue:=fun v=>ref o.ask ⌊pointRadius k N q.val Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs
  have info:=scales q.val o (incomingData q).1 (incomingData q).2.1.le qc
  have b0 : 0≤b:=mul_nonneg (mul_nonneg (by norm_num) LateInternalReferenceBudget.Kp.le) info.1.le
  have qp:=(incomingData q).1.pos
  have qp' : q.val≠1:=(incomingData q).1.ne_one
  have adm : q.val=1 ∨ admissible q.val Q r t:=Or.inr ad
  have kind : PhysicalLateMainLaw.Kind k N q.val:=Or.inr ⟨q,rfl⟩
  have Dp:=zero_lt_one.trans_le geo.1
  have toPoint (v : ℕ×ℕ) (hv : v∈S) : PointData q.val (y N) (M N) V Q r t v :=
    FifthChildAlgebra.pointData t hQ hr hv
  have tD (v : ℕ×ℕ) (hv : v∈S) : densityValue v≤b :=
    info.2.2.2.2.2 (AuxiliaryEnvelopeAtPoint.site (toPoint v hv))
  have d0 (v : ℕ×ℕ) : 0≤densityValue v:=PhysicalPointTest.refNonneg o.ask _ (FifthSourceUnit.step Q r v).natAbs
  have mass:=root n deg q large Q r f t ad (fun _=>0) (by simp)
  have ep : 0<finiteMass N.size σ E:=(div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le mass.1
  have jp : 0<N.size:=(by decide : 0<64).trans_le large
  have sp:=NativeLateMainRootTape.sigmaPos k large
  have pointBounds (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
      |F v x|≤1 ∧ 0≤Y v x ∧ 0≤Y v x-F v x ∧ Y v x-F v x≤p₂*b:=by
    let vS:=AuxiliaryEnvelopeAtPoint.site (toPoint v hv)
    have hN:=(bounds (e₀ N) eligibleAt vS.h 1 1 vS.pos vS.high (by decide)
      (Nat.mul_pos (by decide : 0<(2:ℕ)) (Nat.pow_pos (Nat.pow_pos (by decide)))) (by decide) (Nat.pow_pos (by decide))).1
    have p:=proxy q.val vS.h vS.b vS.t o qp qc vS.pos vS.low vS.high vS.left vS.right vS.t0 vS.t1 (value q.val Q r f v x)
    have z:=mul_le_mul (prices.2.2 vS.h hN) (tD v hv) (d0 v) (rpow_nonneg Dp.le _)
    exact ⟨p.1,((test o.ask).unit _).1,p.2.1,p.2.2.2.trans z⟩
  let U:=(2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
  have pairBounds (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w) :
      finiteMean N.size σ E (fun x => Y v x*Y w x)≤p₃*b^2 ∧ finiteMean N.size σ E (Y v)≤p₁*b:=by
    have z:=positive n q.val (y N) Q r deg kind qc hQ hr rough irr mon fd base t adm v w (toPoint v hv) (toPoint w hw) ne o o
    simp only [PhysicalLateMainLaw.finite,if_neg qp'] at z
    have pL : 8*(U^2+2)+1≤p₃:=prices.1
    have pM : 8*(U*(2*(N.size:ℝ)+3)+2)+1≤p₁:=prices.2.1
    have hitB : |finiteMean N.size σ E (fun x=>Y v x*Y w x)|≤(8*(U^2+2)+1)*densityValue v*densityValue w:=z.2.2.1
    have hitL : |finiteMean N.size σ E (Y v)|≤(8*(U*(2*(N.size:ℝ)+3)+2)+1)*densityValue v:=z.2.2.2
    refine ⟨?_,?_⟩
    · exact @capTwo _ _ p₃ (densityValue v) (densityValue w) b (d0 v) (d0 w) b0 (tD v hv) (tD w hw) pL (rpow_nonneg Dp.le _) hitB
    · exact @capOne _ _ p₁ (densityValue v) b (d0 v) (tD v hv) pM (rpow_nonneg Dp.le _) hitL
  have far (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w)
      (gap : 1/(mesh N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      finiteMean N.size σ E (fun x=>F v x*F w x)≤η*b^2:=by
    have z:=signed n q.val (y N) Q r deg kind qc hQ hr rough irr mon fd base t adm v w (toPoint v hv) (toPoint w hw) ne
      (FifthChildRationalGrid.meshEq N ▸ gap) o o
    simp only [PhysicalLateMainLaw.finite,if_neg qp'] at z
    have dmul : densityValue v*densityValue w≤b^2:=by rw [pow_two];exact mul_le_mul (tD v hv) (tD w hw) (d0 w) b0
    have price:=mul_le_mul dmul trim (add_nonneg (rpow_nonneg Dp.le _) (rpow_nonneg Dp.le _)) (sq_nonneg b)
    exact (le_abs_self _).trans (z.2.2.2.trans (price.trans_eq (mul_comm _ _)))
  have step : 2*p₃≤p := by
    have z := mul_le_mul_of_nonneg_right D2 (rpow_nonneg Dp.le (600010:ℝ))
    dsimp only [p,p₃]
    rw [show (D N)*(D N)^(600010:ℝ)=(D N)^(600011:ℝ) by
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dp]
      norm_num] at z
    exact z
  have dp : p₁+p₂≤p := by
    have x := rpow_le_rpow_of_exponent_le geo.1 (show (300010:ℝ)≤600010 by norm_num)
    have y := rpow_le_rpow_of_exponent_le geo.1 (show (17000:ℝ)≤600010 by norm_num)
    dsimp only [p₁,p₂,p₃] at *
    linarith only [x,y,step]
  have pp : p₃+p₂^2≤p := by
    have a : p₂^2≤p₃ := by
      dsimp only [p₂,p₃]
      rw [pow_two,←rpow_add Dp]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [a,step]
  refine ⟨ep,mass.2.1,?_⟩
  by_cases few : S.card≤1
  · have small : finiteMean N.size σ E (fun x => (∑v∈S,F v x)^2)≤1 := by
      rw [←OriginalUniformBandMix.rootMeanConst E ep (1:ℝ)]
      apply OriginalUniformBandMix.rootMeanMono sp jp E ep.le
      intro x
      have a := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (s:=S) (fun v hv => (pointBounds v hv x).1))
      rw [sum_const,nsmul_eq_mul,mul_one] at a
      have h : |∑v∈S,F v x|≤(1:ℝ) := a.trans (by exact_mod_cast few)
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)
    apply small.trans
    have p0 : 0≤p := rpow_nonneg Dp.le _
    have eta0 : 0≤η := rpow_nonneg Dp.le _
    change 1≤1+p*b*(S.card:ℝ)+p*b^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+
      η*b^2*(S.card:ℝ)^2
    have a := mul_nonneg (mul_nonneg p0 b0) (Nat.cast_nonneg S.card)
    have b' := mul_nonneg (mul_nonneg p0 (sq_nonneg b)) (Nat.cast_nonneg (FifthChildSlopeGrid.pairSet (mesh N) S).card)
    have c := mul_nonneg (mul_nonneg eta0 (sq_nonneg b)) (sq_nonneg (S.card:ℝ))
    linarith only [a,b',c]
  · have actual := MainFibreResidualSquare.squareByPositive E S Y F p p₁ p₂ p₃ b η
      jp sp ep (lt_of_not_ge few) b0 (rpow_nonneg Dp.le _) (rpow_nonneg Dp.le _)
      dp pp pointBounds pairBounds far
    change _≤1+p*b*(S.card:ℝ)+p*b^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+
      η*b^2*(S.card:ℝ)^2
    exact actual.trans (by linarith only)

end LateInternalConditional
#print axioms LateInternalConditional.actual
