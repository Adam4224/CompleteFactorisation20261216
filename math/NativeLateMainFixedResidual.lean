module

public import NativeLateMainFixedSite
public import PhysicalLateMainSigned
public import NativeLateMainFixedTag
public import PhysicalLateMainConditional
public import MainRoutedOwnTailCore
public import PhysicalLateMainPositive
public import PhysicalLateMainProxyCap
public import PhysicalLateMainCountScales
public import MainRoutedEarlyResidual
import all MainRoutedEarlyResidual

@[expose] public section

/-! Astra 6.2. Signed-square bound on one actual late source fibre, with the original unmarked finite coefficient tape and close pairs. -/
noncomputable section
namespace NativeLateMainFixedResidual
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (mesh fieldHeight)
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingPublic (BaseFamily)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainDenominator
open NativeLateMainGeometry (childExponent sourceExponent)
open OriginalMainCalibration (Mode)
open FifthChildAlgebra (PointData)
open FifthChildPointCase (value)
open PhysicalPointTest (Request test ref)
open OriginalSignedRootTape (finiteMean finiteMass)
open PhysicalLateMainConditional (residualValue)
open MainRoutedSchedule (Tagged)
open MainFibreResidualSquare (powerPrice residualPrice)
open private capTwo from MainRoutedEarlyResidual
open scoped Classical Topology BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (i : Fin 5) :
    ∀ᶠ N : ℕ in atTop,∀(s n : ℕ),Bands N i s → n+2=mainDegree N →
    ∀p : ℕ,p.Prime → p∈Ioc (2^(s-1)) (2^s) → (∀p : ℕ,p.Prime → p≤2*lowEdge s → ¬p∣N) →
    ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
    ∀base : BaseFamily N n (M N) B₂,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
    let f:=base.form Q r
    let σ:=sigma k N
    let b:=cap k N i 1
    let S:=NativeLateMainFixedTag.rationalPoints k N i p Q r
    let F:=residualValue (q:=1) (Q:=Q) (r:=r) k N i f
    0<b ∧
    FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun c=>(∑v∈S,F v c)^2)≤(S.card:ℝ)+
      powerPrice N*b^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+MainFibreResidualSquare.residualPrice N*b^2*(S.card:ℝ)^2:=by
  filter_upwards [PhysicalLateMainSigned.original rh grh late i 1 zero_lt_one,
    PhysicalLateMainPositive.original rh grh late i 1 zero_lt_one,PhysicalLateMainProxyCap.point rh grh late i 1 zero_lt_one,
    NativeLateMainDenominator.siteClose late rh,PhysicalLateMainMargins.integers late,OriginalMainLocalCount.scalarPrices,
    OriginalMainVolumeBudget.published,actualGuards late,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,Dtop.eventually_ge_atTop 2,geometry] with N signed positive proxy sites bounds prices trim guards large D2 geo
  intro s n band deg tagp primeTag memTag rough B₂ irr mon fd base Q hQ r hr f σ b S F
  let V:=sourceWidth k N i
  let p:=powerPrice N
  let η:=MainFibreResidualSquare.residualPrice N
  let p₂:=(D N)^(17000:ℝ)
  let p₃:=(D N)^(600010:ℝ)
  let o : Mode (sourceExponent k N i) (childExponent k N i) 1 zero_lt_one:=.ordinary
  let Y:=(fun (v : ℕ×ℕ) (x : Fin (n+2)→ℤ)=>(test o.ask).read (value 1 Q r f v x))
  let densityValue:=fun v=>FixedContentBand.dens (childExponent k N i) ⌊pointRadius k N 1 Q r v⌋₊ 1
  have g:=guards i s band
  have qp : 0<(1:ℕ) := Nat.one_pos
  have qc : 1≤childCeiling k N i := Nat.pow_pos (by decide)
  let t : ZMod 1 := 0
  have adm : (1:ℕ)=1 ∨ admissible 1 Q r t := Or.inl rfl
  have kind : PhysicalLateMainLaw.Kind k N 1 := Or.inl rfl
  have Dp:=zero_lt_one.trans_le geo.1
  have toPoint (v : ℕ×ℕ) (hv : v∈S) : PointData 1 (2*lowEdge s) (M N) V Q r t v:=by
    with_reducible exact @NativeLateMainFixedSite.pointData k N tagp Q r s i g primeTag memTag hQ hr v hv
  let refSite := NativeLateMainDenominator.referenceSite g V
    (div_le_self (Nat.cast_nonneg V) (by norm_num)) le_rfl
  have bP : 0<b := mul_pos (by norm_num) (sites i 1 qp qc refSite refSite).1
  have b0 := bP.le
  have tD (v : ℕ×ℕ) (hv : v∈S) : densityValue v≤b:=by
    have l := (sites i 1 qp qc (AuxiliaryEnvelopeAtPoint.site (toPoint v hv)) refSite).2
    have a := (abs_le.mp l).2
    have d : 2*OriginalScalarScoreTypical.delta N≤1 := by
      unfold OriginalScalarScoreTypical.delta
      have h := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
      linarith only [h]
    have h := mul_le_mul_of_nonneg_right d (sites i 1 qp qc refSite refSite).1.le
    change densityValue v-(density k N i 1 V)≤_ at a
    change _≤1*density k N i 1 V at h
    change _≤2*density k N i 1 V
    linarith only [a,h]
  have d0 (v : ℕ×ℕ) : 0≤densityValue v:=
    PhysicalPointTest.refNonneg o.ask ⌊pointRadius k N 1 Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs
  have p30 : 0≤p₃ := rpow_nonneg Dp.le (600010:ℝ)
  have pp0 : 0≤p₂ := rpow_nonneg Dp.le (17000:ℝ)
  have jp : 0<N.size:=(by decide : 0<64).trans_le large
  have sp:=NativeLateMainRootTape.sigmaPos k large
  have pointBounds (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
      |F v x|≤1 ∧ 0≤Y v x ∧ 0≤Y v x-F v x ∧ Y v x-F v x≤p₂*b:=by
    let vS:=AuxiliaryEnvelopeAtPoint.site (toPoint v hv)
    have hN : vS.h≤N :=(bounds i vS.h 1 1 vS.pos vS.high (by decide)
      (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))) (by decide) (Nat.pow_pos (by decide))).1
    have p:=proxy 1 vS.h vS.b vS.t o qp qc vS.pos vS.low vS.high vS.left vS.right vS.t0 vS.t1 (value 1 Q r f v x)
    let c : ℝ:=2*(vS.h.size:ℝ)*exp (4+32*257*L N)
    have cLe : c≤p₂:=prices.2.2 vS.h hN
    have z : c*densityValue v≤p₂*b := by
      calc
        _ ≤ p₂*densityValue v:=mul_le_mul_of_nonneg_right cLe (d0 v)
        _ ≤ p₂*b:=by
          have Dv : densityValue v≤b := by with_reducible exact @tD v hv
          have u:=mul_nonneg pp0 (sub_nonneg.mpr Dv)
          nlinarith only [u]
    have hit : 0≤Y v x := ((test o.ask).unit _).1
    have neg : |F v x|≤1 := by
      simpa only [F,PhysicalLateMainConditional.residualValue,pointRadius,vS,AuxiliaryEnvelopeAtPoint.site,o,OriginalMainCalibration.Mode.ask] using p.1
    have sub : 0≤Y v x-F v x := by
      simpa only [F,Y,PhysicalLateMainConditional.residualValue,pointRadius,vS,AuxiliaryEnvelopeAtPoint.site,o,OriginalMainCalibration.Mode.ask] using p.2.1
    have capV : Y v x-F v x≤c*densityValue v := by
      simpa only [F,Y,c,PhysicalLateMainConditional.residualValue,pointRadius,vS,AuxiliaryEnvelopeAtPoint.site,densityValue,
        o,OriginalMainCalibration.Mode.ask,PhysicalPointTest.ref] using p.2.2.2
    exact ⟨neg,hit,sub,capV.trans z⟩
  let U:=(2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
  have pairBounds (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w) :
      FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x => Y v x*Y w x)≤p₃*b^2:=by
    have pv : PointData 1 (2*lowEdge s) (M N) V Q r t v := by with_reducible exact @toPoint v hv
    have pw : PointData 1 (2*lowEdge s) (M N) V Q r t w := by with_reducible exact @toPoint w hw
    have h : |PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N σ f t
        (fun x=>Y v x*Y w x)|≤(8*(U^2+2)+1)*densityValue v*densityValue w := by
      exact (@positive n 1 (2*lowEdge s) Q r deg kind qc hQ hr rough B₂ irr mon fd base t adm v w pv pw ne o o).2.2.1
    have pL : 8*(U^2+2)+1≤p₃:=prices.1
    have hitB : |FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>Y v x*Y w x)|≤
        (8*(U^2+2)+1)*densityValue v*densityValue w:=by
      simpa only [PhysicalLateMainLaw.finite,eq_self,if_true,FifthOwnFieldCount.finiteMean] using h
    have dv : densityValue v≤b := by with_reducible exact @tD v hv
    have dw : densityValue w≤b := by with_reducible exact @tD w hw
    exact @capTwo _ _ p₃ (densityValue v) (densityValue w) b (d0 v) (d0 w) b0 dv dw pL p30 hitB
  have far (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w)
      (gap : 1/(mesh N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>F v x*F w x)≤η*b^2:=by
    have pv : PointData 1 (2*lowEdge s) (M N) V Q r t v := by with_reducible exact @toPoint v hv
    have pw : PointData 1 (2*lowEdge s) (M N) V Q r t w := by with_reducible exact @toPoint w hw
    have g' : 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| :=
      FifthChildRationalGrid.meshEq N ▸ gap
    have raw : |PhysicalLateMainLaw.finite (Q:=Q) (a:=r) N σ f t
        (fun x=>F v x*F w x)|≤densityValue v*densityValue w*((D N)^(-8*B N+800001)+(D N)^(-8*B N)) := by
      exact (@signed n 1 (2*lowEdge s) Q r deg kind qc hQ hr rough B₂ irr mon fd base t adm v w pv pw ne g' o o).2.2.2
    have sBound : |FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>F v x*F w x)|≤
        densityValue v*densityValue w*((D N)^(-8*B N+800001)+(D N)^(-8*B N)):=by
      simpa only [PhysicalLateMainLaw.finite,eq_self,if_true,FifthOwnFieldCount.finiteMean] using raw
    have dv : densityValue v≤b := by with_reducible exact @tD v hv
    have dw : densityValue w≤b := by with_reducible exact @tD w hw
    have dmul : densityValue v*densityValue w≤b^2:=by rw [pow_two];exact mul_le_mul dv dw (d0 w) b0
    have price:=mul_le_mul dmul trim (add_nonneg (rpow_nonneg Dp.le _) (rpow_nonneg Dp.le _)) (sq_nonneg b)
    exact (le_abs_self _).trans (sBound.trans (price.trans_eq (mul_comm _ _)))
  have step : 2*p₃≤p := by
    have z := mul_le_mul_of_nonneg_right D2 (rpow_nonneg Dp.le (600010:ℝ))
    dsimp only [p,p₃]
    rw [show (D N)*(D N)^(600010:ℝ)=(D N)^(600011:ℝ) by
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dp]
      norm_num] at z
    exact z
  have pp : p₃+p₂^2≤p := by
    have a : p₂^2≤p₃ := by
      dsimp only [p₂,p₃]
      rw [pow_two,←rpow_add Dp]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [a,step]
  refine ⟨bP,?_⟩
  let A := (FifthChildSlopeGrid.pairSet (mesh N) S).card
  let Y' := fun v x=>Y v x-F v x
  let Ct := fun _ : ℕ×ℕ=>b
  let φ := (A:ℝ)/(S.card:ℝ)^2
  have Aeq : φ*((S.card:ℝ)*b)^2=(A:ℝ)*b^2 := by
    by_cases ex : (S.card:ℝ)=0
    · have z : S.card=0 := by exact_mod_cast ex
      have empty := card_eq_zero.mp z
      have e : S.product S=(∅ : Finset ((ℕ×ℕ)×(ℕ×ℕ))) := by
        rw [empty]
        exact Finset.empty_product (∅ : Finset (ℕ×ℕ))
      have az : A=0 := by
        dsimp only [A,FifthChildSlopeGrid.pairSet]
        rw [e,filter_empty,card_empty]
      simp only [φ,az,z,Nat.cast_zero,zero_div,zero_mul]
    · dsimp only [φ]
      field_simp [ex]
  have normClose : (∑z∈(S.product S).filter (fun z =>
      z.1≠z.2 ∧ |(z.2.1:ℝ)/z.2.2-(z.1.1:ℝ)/z.1.2|<1/(mesh N:ℝ)), Ct z.1*Ct z.2)≤φ*(∑v∈S,Ct v)^2 := by
    have e : (S.product S).filter (fun z =>
        z.1≠z.2 ∧ |(z.2.1:ℝ)/z.2.2-(z.1.1:ℝ)/z.1.2|<1/(mesh N:ℝ))=
          FifthChildSlopeGrid.pairSet (mesh N) S := by
      unfold FifthChildSlopeGrid.pairSet
      exact Finset.filter_congr (fun _ _ => Iff.rfl)
    rw [e]
    simp only [Ct,sum_const,nsmul_eq_mul,Aeq,←pow_two]
    exact le_rfl
  have nCore (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (neq : v≠w) :
      FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>Y v x*Y w x)≤p₃*(Ct v*Ct w) := by
    have h : FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>Y v x*Y w x)≤p₃*b^2 :=
      by with_reducible exact @pairBounds v hv w hw neq
    simpa only [Ct,pow_two] using h
  have fCore (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (neq : v≠w)
      (sep : 1/(mesh N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>F v x*F w x)≤η*(Ct v*Ct w) := by
    have h : FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun x=>F v x*F w x)≤η*b^2 :=
      by with_reducible exact @far v hv w hw neq sep
    simpa only [Ct,pow_two] using h
  have core := MainRoutedOwnTailCore.diagonalAndPairs S Y F Y' Ct φ p₃ p₂ η (mesh N) sp jp
    p30 pp0 (rpow_nonneg Dp.le _)
    (fun _ _=>b0) (fun _ _=>by dsimp only [Y'];ring) pointBounds nCore fCore normClose
  simp only [Ct,sum_const,nsmul_eq_mul] at core
  rw [mul_assoc (p₃+p₂^2) φ _,Aeq] at core
  have h := mul_le_mul_of_nonneg_right pp (mul_nonneg (Nat.cast_nonneg A) (sq_nonneg b))
  change _≤(S.card:ℝ)+p*b^2*(A:ℝ)+η*b^2*(S.card:ℝ)^2
  exact core.trans (by nlinarith only [h])
end NativeLateMainFixedResidual
