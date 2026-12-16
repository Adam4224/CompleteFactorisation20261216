module

public import MainEnvelopeAtPoint
public import OriginalMainProxyMoment

@[expose] public section

/-! Astra 6.2. The ordinary and complete-band signed square on each
printed main fibre that passes the exact rational population and close-pair tests. -/
noncomputable section
namespace MainFibreResidualSquare

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalSignedRootTape
open OriginalMainLocalCount FifthChildAlgebra PhysicalPointTest OriginalMainProxyMoment
open OriginalUniformBandMix (rootMeanMono rootMeanConst)
open FifthOwnRationalPopulation (mesh timeTop)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12500
set_option maxHeartbeats 13000000

def powerPrice (N : ℕ) : ℝ := (D N)^(600011:ℝ)
def residualPrice (N : ℕ) : ℝ := (D N)^(-7*B N)

theorem payments : ∀ᶠ N : ℕ in atTop,
    powerPrice N*exp (-(2/1000:ℝ)*H N)≤residualPrice N ∧
    powerPrice N/sqrt (ShortDescent.angleBins N:ℝ)≤residualPrice N := by
  filter_upwards [OriginalWeightedExcess.exponentialReserve 7 600011 (2/1000) (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.meshPrices 14 1200022 1 (by norm_num) (by norm_num) (by norm_num),geometry]
    with N diagonal near geo
  have dp := zero_lt_one.trans_le geo.1
  have j0 : 0<(ShortDescent.angleBins N:ℝ) := Nat.cast_pos.mpr near.1
  have e1 : (D N)^(600011:ℝ)*(D N)^(-(7*B N+600011))=residualPrice N := by
    rw [←rpow_add dp];unfold residualPrice;congr 1;ring
  have e2 : (D N)^(1200022:ℝ)*(D N)^(-(14*B N+1200022))=(residualPrice N)^2 := by
    rw [←rpow_add dp,residualPrice,pow_two,←rpow_add dp];congr 1;ring
  constructor
  · exact (mul_le_mul_of_nonneg_left diagonal (rpow_nonneg dp.le _)).trans_eq e1
  · have Q0 : 0≤powerPrice N/sqrt (ShortDescent.angleBins N:ℝ) :=
      div_nonneg (rpow_nonneg dp.le _) (sqrt_nonneg _)
    have R0 : 0≤residualPrice N := rpow_nonneg dp.le _
    rw [←abs_of_nonneg Q0,←abs_of_nonneg R0]
    apply sq_le_sq.mp
    rw [div_pow,sq_sqrt j0.le,powerPrice,pow_two ((D N)^(600011:ℝ)),←rpow_add dp]
    norm_num only
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left near.2.1 (rpow_nonneg dp.le _)).trans_eq e2


theorem squareByPositive {d j σ J : ℕ} (E : Set (Fin d→ℤ)) (S : Finset (ℕ×ℕ))
    (Y F : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) (p P₁ P₂ P₃ b η : ℝ)
    (jp : 0<j) (sp : 0<σ) (ep : 0<finiteMass j σ E) (size : 1<S.card)
    (b0 : 0≤b) (a0 : 0≤P₂) (η0 : 0≤η)
    (m1 : P₁+P₂≤p) (m2 : P₃+P₂^2≤p)
    (PointBounds : ∀v∈S,∀x,|F v x|≤1 ∧ 0≤Y v x ∧ 0≤Y v x-F v x ∧ Y v x-F v x≤P₂*b)
    (PairBounds : ∀v∈S,∀w∈S,v≠w →
      finiteMean j σ E (fun x => Y v x*Y w x)≤P₃*b^2 ∧ finiteMean j σ E (Y v)≤P₁*b)
    (separated : ∀v∈S,∀w∈S,v≠w → 1/(J:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      finiteMean j σ E (fun x => F v x*F w x)≤η*b^2) :
    finiteMean j σ E (fun a => (∑v∈S,F v a)^2)≤
      p*b*(S.card:ℝ)+p*b^2*(FifthChildSlopeGrid.pairSet J S).card+η*b^2*(S.card:ℝ)^2 := by
  have diag (v : ℕ×ℕ) (hv : v∈S) : finiteMean j σ E (fun x => F v x*F v x)≤p*b := by
    have different : ∃w∈S,v≠w := by
      by_contra! h
      have sub : S⊆{v} := fun w hw => mem_singleton.mpr (h w hw).symm
      have z := card_le_card sub
      rw [card_singleton] at z
      exact (not_le_of_gt size) z
    obtain ⟨w,hw,different⟩ := different
    have first := (PairBounds v hv w hw different).2
    have z : finiteMean j σ E (fun x => F v x*F v x)≤finiteMean j σ E (fun x => Y v x+P₂*b) := by
      apply rootMeanMono sp jp E ep.le
      intro x
      obtain ⟨unit,y0,a0,cap⟩ := PointBounds v hv x
      have z := mul_le_mul_of_nonneg_right unit (abs_nonneg (F v x))
      rw [←pow_two,sq_abs,one_mul] at z
      have k : |F v x|≤Y v x+(Y v x-F v x) := abs_le.mpr
        (by constructor <;> linarith only [y0,a0])
      nlinarith only [z.trans k,cap]
    apply z.trans
    rw [rootMeanAdd,rootMeanConst E ep]
    exact (add_le_add_left first _).trans (by rw [←add_mul];exact mul_le_mul_of_nonneg_right m1 b0)
  have near (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (angle : FifthChildSlopeGrid.close J v w) :
      finiteMean j σ E (fun x => F v x*F w x)≤p*b^2 := by
    have first := (PairBounds v hv w hw angle.1).1
    have z : finiteMean j σ E (fun x => F v x*F w x)≤
        finiteMean j σ E (fun x => Y v x*Y w x+(P₂*b)^2) := by
      apply rootMeanMono sp jp E ep.le
      intro x
      obtain ⟨_,v0,pv0,pvc⟩ := PointBounds v hv x
      obtain ⟨_,w0,pw0,pwc⟩ := PointBounds w hw x
      have t := mul_le_mul pvc pwc pw0 (mul_nonneg a0 b0)
      nlinarith only [t,mul_nonneg v0 pw0,mul_nonneg w0 pv0]
    apply z.trans
    rw [rootMeanAdd,rootMeanConst E ep]
    apply (add_le_add_left first _).trans
    rw [mul_pow,←add_mul]
    exact mul_le_mul_of_nonneg_right m2 (sq_nonneg b)
  exact OriginalMainWeightedAggregate.conditionalSquare j σ J E S F
    (p*b) (p*b^2) (η*b^2) (mul_nonneg η0 (sq_nonneg b)) diag near separated


theorem normalize {d j σ : ℕ} (E : Set (Fin d→ℤ)) (Z : (Fin d→ℤ)→ℝ)
    (P H η m b n c J C D : ℝ) (P0 : 0≤P) (η0 : 0≤η) (mp : 0<m) (bp : 0<b) (np : 0<n)
    (dp : 0<D) (pop : m/2≤n) (lo : exp ((2/1000:ℝ)*H)≤m*b)
    (close : c≤m^2/sqrt J) (popd : n*b≤C*D)
    (diag : P*exp (-(2/1000:ℝ)*H)≤η) (near : P/sqrt J≤η)
    (residual : finiteMean j σ E (fun x => (Z x)^2)≤P*b*n+P*b^2*c+η*b^2*n^2) :
    finiteMean j σ E (fun a => (Z a/D)^2)≤7*C^2*η := by
  have parea : 0<n*b := mul_pos np bp
  have first : P*b*n≤2*η*(n*b)^2 := by
    have inv : 1/(m*b)≤exp (-(2/1000:ℝ)*H) := by
      have p := one_div_le_one_div_of_le (exp_pos _) lo
      rw [show -(2/1000:ℝ)*H= -((2/1000:ℝ)*H) by ring,exp_neg,←one_div]
      exact p
    have p := (mul_le_mul_of_nonneg_left inv P0).trans diag
    have z := (div_le_iff₀ (mul_pos mp bp)).mp (by
      rw [mul_one_div] at p
      exact p : P/(m*b)≤η)
    have nb : m*b≤2*(n*b) := by
      have a := mul_le_mul_of_nonneg_right (show m≤2*n by linarith only [pop]) bp.le
      linarith only [a]
    have v := mul_le_mul_of_nonneg_left nb η0
    have k := mul_le_mul_of_nonneg_right (z.trans v) parea.le
    linarith only [k,show P*b*n=P*(n*b) by ring,
      show η*(2*(n*b))*(n*b)=2*η*(n*b)^2 by ring]
  have second : P*b^2*c≤4*η*(n*b)^2 := by
    have p := mul_le_mul_of_nonneg_left close (mul_nonneg P0 (sq_nonneg b))
    have nb := pow_le_pow_left₀ mp.le (show m≤2*n by linarith only [pop]) 2
    have q := mul_le_mul near nb (sq_nonneg m) η0
    have z := mul_le_mul_of_nonneg_right q (sq_nonneg b)
    calc
      _ ≤ P*b^2*(m^2/sqrt J) := p
      _ = (P/sqrt J*m^2)*b^2 := by ring
      _ ≤ η*(2*n)^2*b^2 := z
      _ = _ := by ring
  have third : η*b^2*n^2=η*(n*b)^2 := by ring
  have paid := (add_le_add (add_le_add first second) third.le)
  have raw : finiteMean j σ E (fun a => (Z a)^2)≤7*η*(n*b)^2 :=
    residual.trans (paid.trans_eq (by ring))
  have a := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ parea.le popd 2) (mul_nonneg (by norm_num : (0:ℝ)≤7) η0))
  have final := raw.trans a
  have eq : (fun a : Fin d→ℤ => (Z a/D)^2)=(fun a => (1/D^2)*(Z a)^2) := by
    funext a
    rw [div_pow,div_eq_mul_inv,one_div,mul_comm]
  rw [eq,rootMeanScale]
  apply (mul_le_mul_of_nonneg_left final (one_div_nonneg.mpr (sq_nonneg D))).trans_eq
  field_simp [dp.ne']


theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q : ℕ) [Fact q.Prime],n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := OriginalMainRootedResidual.printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let S := childBox q (y N) (M N) V Q r s
    let d := ∑v∈S,density N q Q r o.ask v
    let f := fieldForm A Q r
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let σ := ShortScorePhysicalWidth.sigma N
    let F := fun (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) =>
      OriginalMainRootedResidual.residual N (FifthSourceUnit.step Q r v).natAbs o.ask
        (FifthChildPairAtSearch.radius N q Q r v) (FifthChildPointCase.value q Q r f v a)
    m/2≤(S.card:ℝ) →
    MainInternalRationalGrid.slopeClose N e q Q r s≤m^2/sqrt (ShortDescent.angleBins N:ℝ) →
    S.Nonempty ∧ 0<d ∧ 0<finiteMass N.size σ E ∧
    finiteMean N.size σ E (fun a => ((∑v∈S,F v a)/d)^2)≤
      7*(AuxiliaryOuterBand.factor ω)^2*residualPrice N := by
  filter_upwards [scalarPrices,OriginalMainNearTape.transfer,OriginalMainNearTape.original rh grh ω ω0,
    OriginalMainRootedResidual.originalBudget rh grh ω ω0,OriginalMainProxyCap.point rh ω ω0,
    OriginalMainPhysicalVolume.integerSize,MainInternalRational.referenceFloor rh,
    MainInternalRational.baseTop.eventually_ge_atTop 3,OriginalMainRootedResidual.printedStep,
    MainEnvelopeAtPoint.original rh grh ω ω0,FifthOwnSeparated.coefficientPrices,
    Dtop.eventually_ge_atTop 2,geometry,payments,OriginalMainVolumeBudget.published,timeTop.eventually_ge_atTop 10]
    with N prices transfer nearPair farPair scalar intSize refFloor base3 step envelopeCmp coeff D2 geo pay farPay bigH
  intro n e q prime deg elo ehi qL qU rough θ o A Q hQ r hr s hs V m S d f E σ F pop close
  let C := AuxiliaryOuterBand.factor ω
  let b := envelope N q V o.ask
  let P := powerPrice N
  let η := residualPrice N
  let form := A Q hQ r hr
  let J := ShortDescent.angleBins N
  let Hq := finiteMean N.size σ E
  let Y := fun (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) =>
    (test o.ask).read (FifthChildPointCase.value q Q r f v x)
  have ⟨θp,θU,ne,_⟩ := step e elo ehi
  have σp : 0<σ := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qL)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have Dp := zero_lt_one.trans_le geo.1
  have bp : 0<b := (exp_pos (-(968/1000:ℝ)*H N)).trans_le (floorEnvelope N q V o.ask)
  have Cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have P0 : 0≤P := rpow_nonneg Dp.le _
  have η0 : 0≤η := rpow_nonneg Dp.le _
  have mL := refFloor e q elo ehi prime.out qL qU
  have mp : 0<m := (exp_pos _).trans_le mL
  have many : 1<S.card := by
    by_contra! z
    have p : (S.card:ℝ)≤1 := by exact_mod_cast z
    have four : 4≤exp ((97/100:ℝ)*H N) := by
      have h := add_one_le_exp ((97/100:ℝ)*H N)
      linarith only [h,bigH]
    change exp ((97/100:ℝ)*H N)≤m at mL
    linarith only [p,pop,mL,four]
  have Sn : S.Nonempty := card_pos.mp ((by decide : 0<1).trans many)
  have ep : 0<finiteMass N.size σ E :=
    let low := (transfer n q Q r deg q2 qY f s hs (fun _ => 0) (by simp)).1
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr prime.out.pos))).trans_le low
  have fields : f=form.form := fieldForm_at A hQ hr
  have lo := mul_le_mul mL (floorEnvelope N q V o.ask) (exp_pos _).le mp.le
  rw [←exp_add,show (97/100:ℝ)*H N+(-(968/1000:ℝ)*H N)=(2/1000:ℝ)*H N by ring] at lo
  have popd : (S.card:ℝ)*b≤C*d := by
    have bounds := sum_le_sum (s:=S) fun v hv =>
      envelopeCmp e q θ o elo ehi θp θU ne prime.out.pos qU σp Q hQ r hr s v hv
    simpa only [sum_const,nsmul_eq_mul,←mul_sum] using bounds
  have cardn : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr Sn)
  have parea : 0<(S.card:ℝ)*b := mul_pos cardn bp
  have dp : 0<d := pos_of_mul_pos_right (parea.trans_le popd) Cp.le
  have PointBounds (v : ℕ×ℕ) (hv : v∈S) (a : Fin (n+2)→ℤ) :
      |F v a|≤1 ∧ 0≤Y v a ∧ 0≤Y v a-F v a ∧ Y v a-F v a≤(D N)^(17000:ℝ)*b := by
    let h := (FifthSourceUnit.step Q r v).natAbs
    let m := FifthChildPointCase.value q Q r f v a
    have pv : PointData q (y N) (M N) V Q r s v := by
      with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
    have hp : 0<h := Int.natAbs_pos.mpr (stepPositive pv).ne'
    have hV : h≤M N*V := stepBound pv
    have kV : 1≤2*V^2 := by
      have vp : 0<V := (Nat.zero_le _).trans_lt (pv.below.trans_le (denominatorLe pv.denominator))
      have z : 1≤V^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ vp.ne')
      omega
    have hN := (intSize e h 1 θ elo ehi θp θU ne hp hV (by decide) kV).1
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip pv
    have bU : v.2≤V := denominatorLe pv.denominator
    have z := scalar e q h v.2 θ ((v.1:ℝ)/v.2) o elo ehi θp θU ne prime.out.pos qU hp hV hN bL bU t0
      (t1.trans (by norm_num)) m
    have d0 : 0≤density N q Q r o.ask v := refNonneg _ _ _
    have lim := (mul_le_mul_of_nonneg_right (prices.2.2 h hN) d0).trans
      (mul_le_mul_of_nonneg_left (boundEnvelope N q V o.ask Q r s hQ hr v hv) (rpow_nonneg Dp.le _))
    exact ⟨z.1,((test o.ask).unit m).1,z.2.1,z.2.2.trans lim⟩
  have PairBounds (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) (different : v≠w) :
      Hq (fun x => Y v x*Y w x)≤(D N)^(600010:ℝ)*b^2 ∧ Hq (Y v)≤(D N)^(300010:ℝ)*b := by
    have z := nearPair n e q (y N) Q r θ form.c form.b deg elo ehi θp θU ne q2 qU hQ hr
      rough form.anchor form.digits form.bits form.evaluation form.binary form.monic form.degree s hs v w hv hw different o o
    have p : density N q Q r o.ask v≤b := boundEnvelope N q V o.ask Q r s hQ hr v hv
    have p' : density N q Q r o.ask w≤b := boundEnvelope N q V o.ask Q r s hQ hr w hw
    have p0 : 0≤density N q Q r o.ask v := refNonneg _ _ _
    have p0' : 0≤density N q Q r o.ask w := refNonneg _ _ _
    have t := mul_le_mul prices.1 (mul_le_mul p p' p0' bp.le) (mul_nonneg p0 p0') (rpow_nonneg Dp.le _)
    have t' := mul_le_mul prices.2.1 p p0 (rpow_nonneg Dp.le _)
    dsimp only [Hq,E,Y]
    rw [fields]
    refine ⟨(le_abs_self _).trans (z.2.2.2.2.1.trans ?_), (le_abs_self _).trans (z.2.2.2.2.2.trans t')⟩
    simpa only [OriginalMainLocalCount.density,pow_two,mul_assoc] using t
  have powStep : 2*(D N)^(600010:ℝ)≤P := by
    have z := mul_le_mul_of_nonneg_right D2 (rpow_nonneg Dp.le (600010:ℝ))
    have id : D N*(D N)^(600010:ℝ)=P := by
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dp]
      norm_num [P,powerPrice]
    exact z.trans_eq id
  have m300 : (D N)^(300010:ℝ)+(D N)^(17000:ℝ)≤P := by
    have p := rpow_le_rpow_of_exponent_le geo.1 (show (17000:ℝ)≤600010 by norm_num)
    have r := rpow_le_rpow_of_exponent_le geo.1 (show (300010:ℝ)≤600010 by norm_num)
    linarith only [p,r,powStep]
  have m600 : (D N)^(600010:ℝ)+((D N)^(17000:ℝ))^2≤P := by
    have p : ((D N)^(17000:ℝ))^2≤(D N)^(600010:ℝ) := by
      rw [pow_two,←rpow_add Dp]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [p,powStep]
  have separated (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (different : v≠w)
      (angle : 1/(J:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      Hq (fun x => F v x*F w x)≤η*b^2 := by
    have z := farPair n e q (y N) Q r θ form.c form.b deg elo ehi θp θU ne q2 qU hQ hr
      rough form.anchor form.digits form.bits form.evaluation form.binary form.monic form.degree s hs v w hv hw
      different angle o o
    dsimp only [Hq,E,F]
    rw [fields]
    apply (le_abs_self _).trans (z.2.2.2.2.2.2.2.trans ?_)
    have b1 := boundEnvelope N q V o.ask Q r s hQ hr v hv
    have b2 := boundEnvelope N q V o.ask Q r s hQ hr w hw
    have p := mul_le_mul b1 b2 ((exp_pos _).trans_le z.2.1).le bp.le
    have d0 := mul_nonneg ((exp_pos _).trans_le z.1).le ((exp_pos _).trans_le z.2.1).le
    apply (mul_le_mul_of_nonneg_left farPay d0).trans
    rw [mul_comm, pow_two]
    exact mul_le_mul_of_nonneg_left p η0
  have residual := squareByPositive (J:=J) E S Y F P ((D N)^(300010:ℝ)) ((D N)^(17000:ℝ))
    ((D N)^(600010:ℝ)) b η jp σp ep many bp.le (rpow_nonneg Dp.le _) η0 m300 m600
    PointBounds (fun v hv w hw diff => PairBounds v w hv hw diff) separated
  change Hq (fun x => (∑v∈S,F v x)^2)≤
    P*b*(S.card:ℝ)+P*b^2*MainInternalRationalGrid.slopeClose N e q Q r s+η*b^2*(S.card:ℝ)^2 at residual
  exact ⟨Sn,dp,ep,normalize E (fun a => ∑v∈S,F v a)
    P (H N) η m b S.card (MainInternalRationalGrid.slopeClose N e q Q r s) J C d
    P0 η0 mp bp cardn dp pop lo close popd pay.1 pay.2 residual⟩
end MainFibreResidualSquare
#print axioms MainFibreResidualSquare.original
