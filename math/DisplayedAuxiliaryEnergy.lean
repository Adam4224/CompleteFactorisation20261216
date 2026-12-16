module

public import NativeAuxiliaryAcceptedAll
public import AuxiliaryNormalizedResidual
public import AuxiliaryProxyConcentration
public import LateAuxiliaryRelativeVariance
import all AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Astra 6.2. Complete-word relative count error on the populated fibres
of the twenty displayed rows, on the original finite mixture. -/
noncomputable section
namespace DisplayedAuxiliaryEnergy
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySignedScales AuxiliaryDividedAnchors
open OriginalMainCalibration PhysicalPointTest AuxiliaryFiniteTransfer
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (hits weight lowerConstant lowerConstant_pos)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open NativeAuxiliaryAcceptedInputs NativeAuxiliaryAcceptedGuards PhysicalAcceptedMoments
open FiniteExpectation OriginalFieldLaw
open OriginalMainProxyConcentration (order error)
open scoped Classical Topology BigOperators
open private admissibleLabel from AuxiliaryPrintedNativeMoments
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

def sites {q : ℕ} (R : Row) (N p Q : ℕ) (t : ℕ×ZMod q) :=
  AuxiliaryTaggedPoints.points q p (alphabet mainD a N) (height d N)
    (alphabet d (value R.width) N) Q t.1 t.2

def centre {q e : ℕ} (R : Row) (N p Q : ℕ) (t : ℕ×ZMod q) (o : Request e) : ℝ :=
  ∑v∈sites R N p Q t,AuxiliaryLocalCount.density N q Q t.1 o v

def populated {q : ℕ} (R : Row) (N p Q : ℕ) (t : ℕ×ZMod q) : Prop :=
  ref R N q p/2≤ (sites R N p Q t).card

def rate (N : ℕ) (ω : ℝ) :=
  4*(D N)^(-7*B N)*(2*AuxiliaryOuterBand.factor ω)^2+18*(error N)^2

private theorem combine {Ω : Type*} (P : Law Ω) (Z U R : Ω→ℝ) (S : ℝ)
    (splitZ : ∀x,Z x=U x+R x) :
    P.mean (fun x=>(Z x/S-1)^2)≤
      2*(P.mean (fun x=>(R x)^2)/S^2)+2*P.mean (fun x=>(U x/S-1)^2) := by
  calc
    _ ≤ P.mean (fun x=>2*(R x)^2/S^2+2*(U x/S-1)^2) := by
      apply P.mono
      intro x _
      rw [splitZ x,add_div,add_comm (U x/S),add_sub_assoc,mul_div_assoc,←div_pow]
      nlinarith only [sq_nonneg (R x/S-(U x/S-1))]
    _ = _ := by
      rw [P.mean_add,
show (fun x=>2*R x^2/S^2)=(fun x=>(2/S^2)*R x^2) by funext;ring]
      simp only [P.mean_scale]
      congr 1

      ring

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],
    ∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0) (jp : 0<N.size),
    let M:=height d N
    let f:=base.form
    ∀ (env : 0<envSize M) (wp : 0<avg q M (weight N f))
      (w0 : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤weight N f Q t),
    let E:=machine (q:=q) jp R p f o.ask env wp w0
    avg q M (fun Q t=>if populated R N p Q t then
      let z : Address q:=⟨Q,t⟩
      E.w Q t*(E.localLaw z).mean (fun x=>(E.Z z x/centre R N p Q t o.ask-1)^2) else 0)≤rate N ω := by
  filter_upwards [AuxiliaryNormalizedResidual.original rh grh row ω ω0,
    AuxiliaryProxyConcentration.field rh grh row ω ω0, NativeAuxiliaryAcceptedInputs.labelData rh grh row ω ω0,
    AuxiliaryActualBudget.trueReference rh row,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1]
    with N residual proxy label floor big
  intro nz n q p inst deg pp tag pc kind req rough B₂ mon irr bd base o jp M f env wp w0 E
  let W:=weight (q:=q) N f
  let m:=ref R N q p
  let Hf:=fun Q (t : ℕ×ZMod q) v x=>AuxiliaryOriginalPair.residual N (FifthSourceUnit.step Q t.1 v).natAbs o.ask
    (AuxiliaryPointDensity.radius d N q Q t.1 v) (FifthChildPointCase.value q Q t.1 (f Q t.1) v x)
  let RF:=fun Q (t : ℕ×ZMod q) a=>∑v∈sites R N p Q t,Hf Q t v a
  let U:=fun Q (t : ℕ×ZMod q) (a : Option (Fin (n+2)→ℤ))=>∑v∈sites R N p Q t,AuxiliaryCompletedLaw.observed
    (fun b=>AuxiliaryPrintedNativeMoments.proxy N (FifthSourceUnit.step Q t.1 v).natAbs o.ask
      (AuxiliaryPointDensity.radius d N q Q t.1 v) (FifthChildPointCase.value q Q t.1 (f Q t.1) v b)) a
  let term:=fun Q (t : ℕ×ZMod q)=>if populated R N p Q t then
    W Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun a=>(RF Q t a)^2)/(centre R N p Q t o.ask)^2 else 0
  have mp : 0<m := (exp_pos _).trans_le (floor q p pp kind req)
  have k2 : 2≤order N:=by
    unfold order
    have h : (2:ℝ)≤(⌈1000*B N⌉₊:ℕ) :=
      (show (2:ℝ)≤1000*B N by linarith only [big]).trans (Nat.le_ceil _)
    exact_mod_cast h
  have res : avg q M term≤2*(D N)^(-7*B N)*(2*AuxiliaryOuterBand.factor ω)^2 := by
    have old:=residual n q p deg pp tag pc kind req rough B₂ mon irr bd base o
    change avg q M term≤_
    exact old
  let clip:=fun Q (t : ℕ×ZMod q)=>if populated R N p Q t then
    W Q t*(E.localLaw ⟨Q,t⟩).mean (fun x=>(E.Z ⟨Q,t⟩ x/centre R N p Q t o.ask-1)^2) else 0
  have estimate (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      clip Q t≤2*term Q t+18*(error N)^2 := by
    by_cases good : populated R N p Q t
    · have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
      have adm := admissibleLabel (kind.imp_right And.left) ht
      have nonempty : (sites R N p Q t).Nonempty := card_pos.mp (Nat.cast_pos.mp ((half_pos mp).trans_le good))
      let S:=centre R N p Q t o.ask
      let P:=E.localLaw ⟨Q,t⟩
      let Z:=E.Z ⟨Q,t⟩
      let Rw:=fun xs : Word=>AuxiliaryCompletedLaw.observed (RF Q t) (PhysicalAuxiliaryCountLaw.completed xs)
      let Uw:=fun xs : Word=>U Q t (PhysicalAuxiliaryCountLaw.completed xs)
      have proxyData:=proxy n q p Q t.1 deg pp kind req hQ hr B₂ base t.2 adm o 2 k2 nonempty

      have proj : P.mean (fun x=>(Uw x/S-1)^2)≤3*(error N)^2:=by
        change (PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=t.1) N jp (f Q t.1) t.2).mean _≤_
        have eq := PhysicalAuxiliaryCountLaw.integrate N jp (f Q t.1) t.2 proxyData.1
          (fun a => (U Q t a/S-1)^2)
        exact eq.trans_le (by simpa only [sq_abs] using! proxyData.2.2)
      have splitZ (x : Word) : Z x=Uw x+Rw x:=by
        change countTape R N p f o.ask Q t.1 t.2 x=_
        unfold countTape
        dsimp only [Uw,Rw]
        cases PhysicalAuxiliaryCountLaw.completed (d:=n+2) x with
        | none => simp [U,AuxiliaryCompletedLaw.observed]
        | some c =>
          simp only [U,RF,AuxiliaryCompletedLaw.observed,Option.elim_some,AuxiliaryPrintedNativeMoments.proxy,Hf,hits,sites]
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro v _
          ring
      have read : P.mean (fun x=>(Rw x)^2)=finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun x=>(RF Q t x)^2):=
        readSecond jp (f Q t.1) t.2 proxyData.1 (RF Q t)
      have per := combine P Z Uw Rw S splitZ
      have bound := add_le_add_right (mul_le_mul_of_nonneg_left proj (by norm_num : (0:ℝ)≤2))
        (2*(P.mean (fun x=>(Rw x)^2)/S^2))
      have nonneg : 0≤W Q t:=w0 Q hQ t ht
      have upper : W Q t≤3 := (label n q p deg pp tag kind req rough B₂ mon irr bd base o Q hQ t ht).2.2.1
      have corr := mul_le_mul_of_nonneg_left (per.trans bound) nonneg
      have up := mul_le_mul_of_nonneg_right upper (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg (by norm_num : (0:ℝ)≤3) (sq_nonneg (error N))))
      rw [read] at corr
      simp only [clip,term,if_pos good]
      change W Q t*P.mean (fun x=>(Z x/S-1)^2)≤2*(W Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2
        (fun x=>(RF Q t x)^2)/S^2)+18*error N^2
      rw [mul_div_assoc,←mul_left_comm (W Q t) 2] 
      rw [mul_add,←mul_assoc] at corr
      nlinarith only [corr,up]
    · simp only [clip,term,if_neg good, mul_zero,zero_add]
      positivity
  have joined:=avgMono estimate
  rw [avgAdd,avgScale] at joined
  exact joined.trans (by
    unfold rate
    have up := avgConst (q:=q) (c:=18*error N^2) (by positivity) env
    nlinarith only [res,up])

end DisplayedAuxiliaryEnergy
