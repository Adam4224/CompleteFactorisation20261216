module

public import NativeAuxiliaryAcceptedAll
public import NativeAuxiliaryThirdTail
public import NativeAuxiliaryAcceptedDisintegrate

@[expose] public section

/-! Astra 6.2. Actual field acceptance preserves the printed true-mean
half-tail, uniformly on all twenty auxiliary requests. -/
noncomputable section
namespace NativeAuxiliaryAcceptedTail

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
open scoped Classical Topology BigOperators
set_option maxHeartbeats 13500000
set_option maxRecDepth 18000

def localTail {Ω : Type*} {q M : ℕ} [NeZero q] (E : Experiment Ω q M) (z : Address q) :=
  (onFibre E z).prob (fun x=>(onFibre E z).mean (E.Z z)/2 < |E.Z z x-(onFibre E z).mean (E.Z z)|)

def tail {Ω : Type*} {q M : ℕ} [NeZero q] (E : Experiment Ω q M) :=
  (avg q M (fun Q t=>E.w Q t*(E.localLaw ⟨Q,t⟩).prob (E.A ⟨Q,t⟩)*localTail E ⟨Q,t⟩)
    /avg q M E.w)/fraction E

theorem tailFormula {Ω : Type*} {q M : ℕ} [NeZero q] (E : Experiment Ω q M) (a0 : 0<fraction E) :
    tail E=(law E).prob (fun x=>(onFibre E x.1).mean (E.Z x.1)/2 < |E.Z x.1 x.2-(onFibre E x.1).mean (E.Z x.1)|)  := by
  let T := fun x : Joint (q:=q) Ω=>(onFibre E x.1).mean (E.Z x.1)/2 <
    |E.Z x.1 x.2-(onFibre E x.1).mean (E.Z x.1)|
  have h := NativeAuxiliaryAcceptedDisintegrate.probability E a0 T
  change (law E).prob T=tail E at h
  exact h.symm

private theorem localShift {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ)
    (move : |(conditioned P A).mean Z-P.mean Z|≤P.mean Z/9) :
    P.prob A*(conditioned P A).prob
      (fun x=>(conditioned P A).mean Z/2< |Z x-(conditioned P A).mean Z|)≤
    P.prob (fun x=>P.mean Z/3< |Z x-P.mean Z|) := by
  apply (AcceptedCountTransfer.restrict_test P A _).trans
  apply P.prob_mono
  intro x _ far
  have triangle := abs_sub_le (Z x) (P.mean Z) ((conditioned P A).mean Z)
  rw [abs_sub_comm (P.mean Z) ((conditioned P A).mean Z)] at triangle
  have lower := (abs_le.mp move).1
  linarith only [far,triangle,move,lower]

private theorem readThird {n q Q r N : ℕ} (jp : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (F : (Fin (n+2)→ℤ)→ℝ) :
    let P := PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=r) N jp f s
    let Z := fun x : Word=>AuxiliaryCompletedLaw.observed F (PhysicalAuxiliaryCountLaw.completed x)
    P.prob (fun x=>P.mean Z/3 < |Z x-P.mean Z|)=
      NativeAuxiliaryThirdTail.indicator (Q:=Q) (r:=r) N f s F := by
  dsimp only
  rw [readMean jp f s mp]
  unfold Law.prob NativeAuxiliaryThirdTail.indicator NativeAuxiliaryThirdTail.failThird
  let μ := finite (Q:=Q) (r:=r) N f s F
  exact PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=r) N jp f s mp
    (fun x=>if μ/3 < |AuxiliaryCompletedLaw.observed F x-μ| then 1 else 0)

def Result (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) : Prop :=
    ∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    ∃ (jp : 0<N.size) (env : 0<envSize M) (wp : 0<avg q M (weight N f))
      (w0 : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤weight N f Q t),
    let E := machine (q:=q) jp R p f o.ask env wp w0
    tail E≤(D N)^(-3*B N)

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,Result R ω ω0 N := by
  filter_upwards [NativeAuxiliaryAcceptedAll.fixed rh grh row ω ω0,
    NativeAuxiliaryThirdTail.original rh grh row ω ω0, labelData rh grh row ω ω0,
    AuxiliaryPrintedNativeMoments.original rh grh row ω ω0,
    Dtop.eventually_ge_atTop (16*AuxiliaryObservedHalfTail.constant ω),
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1,geometry]
    with N accepted third supported rawMom grows B1 geo
  unfold Result
  intro nz odd rough n q p inst deg pp tag pc kind req roughSmall B₂ mon irr bd base o M f
  obtain ⟨jp,env,wp,w0,floor,_,_,_,_,_,localMom⟩ :=
    accepted odd rough n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o
  refine ⟨jp,env,wp,w0,?_⟩
  let E := machine (q:=q) jp R p f o.ask env wp w0
  let Z:=hits (q:=q) R N p f o.ask
  let W:=weight (q:=q) N f
  let c:=AuxiliaryObservedHalfTail.constant ω
  let raw:=avg q M (fun Q t=>W Q t * NativeAuxiliaryThirdTail.indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2))
  have id := supported n q p deg pp tag kind req roughSmall B₂ mon irr bd base o
  have thirdBound : raw≤c*(D N)^(-6*B N) := (third n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o).1
  have wl : (1:ℝ)/8≤avg q M W := (rawMom n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o).1
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      let z : Address q := ⟨Q,t⟩
      W Q t*(E.localLaw z).prob (E.A z)*localTail E z≤
        W Q t*NativeAuxiliaryThirdTail.indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2) := by
    intro z
    let P:=E.localLaw z
    let A:=E.A z
    let Z₀:=E.Z z
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (w0 Q hQ t ht)
    rw [←readThird jp (f Q t.1) t.2 (id Q hQ t ht).1 (Z Q t.1 t.2)]
    by_cases unit : IsUnit (Q:ZMod N)
    · exact localShift P A Z₀ (localMom Q hQ t ht unit).2
    · have zp : P.prob A=0 := forbiddenProbability _ _ unit
      change P.prob A*localTail E z≤_
      rw [zp,zero_mul]
      exact P.mean_nonneg (fun x _=>by split <;> norm_num)
  have h := avgMono per
  change tail E≤_
  unfold tail
  have den : 0<fraction E := (by norm_num : (0:ℝ)<1/2).trans_le floor
  have shape := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h.trans thirdBound) wp.le) den.le
  apply shape.trans
  have c0 : 0≤c := add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have near : c*(D N)^(-6*B N)/avg q M W/fraction E≤(16*c)*(D N)^(-6*B N) := by
    apply (div_le_iff₀ den).mpr
    apply (div_le_iff₀ wp).mpr
    have floorE : (1:ℝ)/2≤fraction E := floor
    have price := mul_le_mul floorE wl (by norm_num : (0:ℝ)≤1/8) den.le
    have power0 : 0≤(D N)^(-6*B N) := rpow_nonneg (zero_le_one.trans geo.1) _
    have β := mul_le_mul_of_nonneg_right price (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) c0) power0)
    nlinarith only [β]
  have bound : 16*c≤(D N)^(3*B N) := grows.trans ((rpow_one _).ge.trans
    (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])))
  refine near.trans ((mul_le_mul_of_nonneg_right bound (rpow_nonneg (by linarith only [geo.1]) _)).trans_eq ?_)
  rw [←rpow_add (by linarith only [geo.1])]
  congr 1
  ring

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ R∈table,Result R ω ω0 N := by
  simp only [←List.mem_toFinset]
  exact (eventually_all_finset table.toFinset).mpr (fun R h=>fixed rh grh (List.mem_toFinset.mp h) ω ω0)

end NativeAuxiliaryAcceptedTail
