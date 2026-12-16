module

public import LateAuxiliaryPhysicalDeficiency
public import LateAuxiliaryPhysicalCountError
public import LateAuxiliaryRelativeVariance
public import LateAuxiliaryRealizedMix
import all AuxiliaryPrintedNativeMoments
import all PhysicalLateAuxiliaryJointMoments

@[expose] public section

/-! Astra 6.2. Relative conditional moments at the actual realized
means of all late auxiliary boxes, before and after setup. -/
noncomputable section
namespace LateAuxiliaryRealizedActual
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryRealizedFloor LateAuxiliaryDeficientRatio LateAuxiliaryIntegratedDeficiency
open LateAuxiliaryPhysicalLaw LateAuxiliaryPrimeMoments LateAuxiliaryProjectionReference
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalFieldLaw FiniteExpectation PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos weight)
open LateAuxiliaryWeightedThin (capFactor)
open LateAuxiliaryWeightedProjection (bias)
open LateAuxiliaryRealizedMix (label word fibre guard)
open scoped Topology Classical BigOperators
open private baseLe from PhysicalLateAuxiliaryJointMoments
open private admissibleLabel from AuxiliaryPrintedNativeMoments
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000

def floorFactor : ℝ := lowerConstant/(16*capFactor)

theorem factorPos : 0<floorFactor :=
  div_pos lowerConstant_pos (mul_pos (by norm_num) (exp_pos _))

def ratioOriginal {j N : ℕ} (S : Setup j N) (o : Request (exponent j S.row N))
    (Q : ℕ) (t : ℕ×ZMod S.q) : ℝ :=
  |second (fibre S.data Q t) (hitsOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o)-1|

def ratioAccepted {j N : ℕ} (S : Setup j N) (o : Request (exponent j S.row N))
    (Q : ℕ) (t : ℕ×ZMod S.q) : ℝ :=
  |second (conditioned (fibre S.data Q t) (guard S.data Q t))
    (hitsOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o)-1|

def Result (j : ℕ) (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ (S : Setup j N),S.row=R → S.p.Coprime S.q →
    Irreducible S.binary → S.binary.Monic → S.binary.natDegree=S.n+2 →
    ∀o : Mode (parentExp j S.row N) (exponent j S.row N) ω ω0,
    let T := S.data
    let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    0<m ∧ ∀mp : 0<m,
      let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let K := conditioned J (fun z=>setup T z.1)
      J.mean (label T (ratioOriginal S o.ask))≤ε ∧
      K.mean (label T (ratioAccepted S o.ask))≤ε

private theorem totalSmall (j : ℕ) (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,
    384*coefficient*exp (-(reserve j/2)*H N)+24*exp (-FifthOwnRationalPopulation.workScale N/4)≤ε/2 := by
  have r0 := half_pos (LateAuxiliaryRows.reservePos j)
  have c0 : 0<coefficient :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (div_nonneg (by norm_num) lowerConstant_pos.le))
  have ⟨_,power,_⟩ := PhysicalLateAuxiliaryErrors.decay j
  filter_upwards [LateAuxiliaryRates.expPrice (384*coefficient) 0 (reserve j/2) (mul_pos (by norm_num) c0) (by norm_num) r0,
    LateAuxiliaryRates.expPrice 24 0 (1/4) (by norm_num) (by norm_num) (by norm_num),
    FifthOwnRationalPopulation.scaleTop.eventually_ge_atTop 1,
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    power.eventually (gt_mem_nhds (show 0<ε/4 by positivity))] with N one two W1 H0 little
  have wH : H N≤FifthOwnRationalPopulation.workScale N := le_mul_of_one_le_left H0.le W1
  have u : exp (-FifthOwnRationalPopulation.workScale N/4)≤exp (-(1/4:ℝ)*H N) :=
    exp_le_exp.mpr (by linarith only [wH])
  have o := mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤24)
  simp only [rpow_zero,mul_one] at one two
  linarith only [one,two,o,little]

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Result j R ω ω0 N ε := by
  let η := ε*floorFactor^2/4
  have ηp : 0<η := div_pos (mul_pos ep (sq_pos_of_pos factorPos)) (by norm_num)
  have bp := (scalePos late R).1
  filter_upwards [LateAuxiliaryPhysicalCountError.original rh grh late row ω ω0 η ηp,
    LateAuxiliaryPhysicalDeficiency.actual rh grh late row ω ω0,
    LateAuxiliaryRealizedFloor.original rh grh late row ω ω0,
    LateAuxiliaryAcceptedFloor.shift rh grh late row ω ω0,
    LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,
    LateAuxiliaryBadField.prospective rh late,totalSmall j ε ep,LateAuxiliaryRootLaw.finite late,
    requestCaps late row,(AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2]
    with N error deficient floor shift room bad massSmall law caps qmin
  intro S eq pq irr mon bd o T rootMass
  have e := error S eq pq irr mon bd o
  have basep : 0<baseCut j N := Nat.pow_pos (by decide)
  have top := (room (baseCut j N) basep (baseLe late N)).2.2.2.1
  have restricted : ∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N :=
    fun l p small=>S.rough l p (small.trans top)
  subst R
  have req := S.request
  have qY := (caps S.q S.p S.qp S.ppos req).2.1
  have pY := (caps S.q S.p S.qp S.ppos req).2.2
  have ptop := (room S.p S.ppos pY).2.2.2.1
  have tag : N.Coprime S.p := (Nat.coprime_of_dvd (fun l pr dv=>
    S.rough l pr ((Nat.le_of_dvd S.ppos dv).trans ptop))).symm
  letI : NeZero N := ⟨S.pos.ne'⟩
  have fail := deficient S rfl pq tag restricted mon irr bd o
  refine ⟨e.2.1,?_⟩
  intro mp J K
  let A := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>setup T z.1
  let d := weightedReference S.q S.p o.ask
  let m := reference j S.row N S.q S.p
  let M := fieldHeight j N
  let V := widthAt j S.row N
  let y := baseCut j N
  let D₀ := fun (Q : ℕ) (_t : ℕ×ZMod S.q)=>LateAuxiliaryBadField.test N Q
  let F := ratioOriginal S o.ask
  let F' := ratioAccepted S o.ask
  let G := fun Q (t : ℕ×ZMod S.q)=>failedOriginal S.p Q t T.jp (S.base.form Q t.1) o.ask
  let H' := fun Q (t : ℕ×ZMod S.q)=>LateAuxiliaryIntegratedDeficiency.bad (j:=j) (r:=S.row) (N:=N) S.p Q t*F' Q t
  let E := fun Q (t : ℕ×ZMod S.q) xs=>
    (hitsOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o.ask xs/d-bias M Q)^2
  let c := 1/floorFactor^2
  have dp := e.1
  have c0 : 0≤c := div_nonneg zero_le_one (sq_nonneg _)
  have eJ : J.mean (word T E)≤η := e.2.2 mp
  obtain ⟨keep,failR,failA⟩ := fail.2 mp
  have ap := (by norm_num : (0:ℝ)<1/2).trans_le keep
  have qKind : S.q=1 ∨ S.q.Prime ∧ 2<S.q := S.kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have prior (Q : ℕ) (_hQ : Q∈fieldPrimes M) (t : ℕ×ZMod S.q) (ht : t∈labels S.q M Q) : weight N T.f Q t≤3 :=
    (law S.n S.q Q t.1 S.degree qY qKind (T.f Q t.1) t.2 (admissibleLabel (S.kind.imp_right And.left) ht)
      (fun _=>0) (by simp)).2.1
  have fbad : J.mean (label T D₀)≤12*exp (-FifthOwnRationalPopulation.workScale N/4) := by
    erw [LateAuxiliaryRealizedMix.meanLabel T mp]
    have x := avgMono (q:=S.q) (M:=M)
      (f:=fun Q t=>weight N T.f Q t*D₀ Q t) (g:=fun Q t=>3*D₀ Q t)
      (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (prior Q hQ t ht)
        (by dsimp only [D₀,LateAuxiliaryBadField.test];split <;> norm_num))
    rw [avgScale] at x
    have h := x.trans (mul_le_mul_of_nonneg_left (bad S.q) (by norm_num))
    apply (div_le_iff₀ mp).mpr
    apply h.trans
    have h := mul_le_mul_of_nonneg_right fail.1 (mul_nonneg (by norm_num : (0:ℝ)≤12) (exp_pos (-FifthOwnRationalPopulation.workScale N/4)).le)
    linarith only [h]
  have kbad : K.mean (label T D₀)≤24*exp (-FifthOwnRationalPopulation.workScale N/4) := by
    have nonneg (z : PhysicalRootedLaw.Tape×ZMod S.q) : 0≤label T D₀ z := by
      dsimp only [label,D₀,LateAuxiliaryBadField.test]
      split <;> norm_num
    have f := conditionalIntegral J A (label T D₀)
    have z : J.mean (OriginalFieldLaw.keep A (label T D₀))≤J.mean (label T D₀) := by
      apply J.mono
      intro z _
      unfold OriginalFieldLaw.keep
      split
      · exact le_rfl
      · exact nonneg z
    change J.prob A*K.mean (label T D₀)=_ at f
    have dz := (eq_div_iff ap.ne').mpr ((mul_comm _ _).trans f)
    rw [dz]
    calc
      _ ≤ (12*exp (-FifthOwnRationalPopulation.workScale N/4))/J.prob A :=
        div_le_div_of_nonneg_right (z.trans fbad) ap.le
      _ ≤ (12*exp (-FifthOwnRationalPopulation.workScale N/4))/(1/2:ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (exp_pos _).le) (by norm_num) keep
      _ = _ := by ring
  have points (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod S.q) (ht : t∈labels S.q M Q) :
      F Q t≤(G Q t+D₀ Q t)+c*(fibre T Q t).mean (E Q t) ∧
        (fibre T Q t).prob (guard T Q t)*F' Q t≤
          (fibre T Q t).prob (guard T Q t)*(H' Q t+D₀ Q t)+c*(fibre T Q t).mean (E Q t) := by
    let P := fibre T Q t
    let I := guard T Q t
    let Z := hitsOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o.ask
    have pe : 0≤c*P.mean (E Q t) := mul_nonneg c0 (P.mean_nonneg (fun _ _=>sq_nonneg _))
    have p0 : 0≤P.prob I := P.mean_nonneg (fun _ _=>by split <;> norm_num)
    have gn : 0≤G Q t := by
      dsimp only [G,failedOriginal]
      exact mul_nonneg (by unfold LateAuxiliaryIntegratedDeficiency.bad AuxiliaryActualRationalLaw.failures;split <;> norm_num) (abs_nonneg _)
    have hn : 0≤H' Q t := by
      dsimp only [H',F',ratioAccepted]
      exact mul_nonneg (by unfold LateAuxiliaryIntegratedDeficiency.bad AuxiliaryActualRationalLaw.failures;split <;> norm_num) (abs_nonneg _)
    by_cases factor : Q∣N
    · have v0 (xs : List (Option ℤ)) : Z xs=0 := guardedZero S.p Q t.1 t.2 (S.base.form Q t.1) o.ask xs factor
      have F1 : F Q t=1 := by
        change |second P Z-1|=1
        simp only [second,v0,zero_pow (by decide : (2:ℕ)≠0),Law.mean_const,zero_div,zero_sub,abs_neg,abs_one]
      have F'1 : F' Q t=1 := by
        change |second (conditioned P I) Z-1|=1
        simp only [second,v0,zero_pow (by decide : (2:ℕ)≠0),Law.mean_const,zero_div,zero_sub,abs_neg,abs_one]
      have df : D₀ Q t=1 := if_pos factor
      rw [F1,F'1,df]
      exact ⟨by linarith only [gn,pe],by
        have q := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn : (1:ℝ)≤H' Q t+1) p0
        exact q.trans (le_add_of_nonneg_right pe)⟩
    have df : D₀ Q t=0 := if_neg factor
    let n := count S.q S.p y M V Q t
    by_cases lack : n<m/2
    · have fail : LateAuxiliaryIntegratedDeficiency.bad (j:=j) (r:=S.row) (N:=N) S.p Q t=1 := if_pos lack
      have F_eq : G Q t=F Q t := by change LateAuxiliaryIntegratedDeficiency.bad (j:=j) (r:=S.row) (N:=N) S.p Q t*F Q t=_;rw [fail,one_mul]
      have F'_eq : H' Q t=F' Q t := by dsimp only [H'];rw [fail,one_mul]
      rw [F_eq,F'_eq,df,add_zero,add_zero]
      exact ⟨le_add_of_nonneg_right pe,le_add_of_nonneg_right pe⟩
    have enough : m/2≤n := le_of_not_gt lack
    have ha := (mem_product.mp (mem_filter.mp ht).1).1
    have ad := admissibleLabel (S.kind.imp_right And.left) ht
    have unit := (ZMod.isUnit_iff_coprime Q N).mpr ((fieldPrimeData hQ).1.coprime_iff_not_dvd.mpr factor)
    have flo := (floor S.n S.q S.p S.degree S.ppos tag S.kind req restricted S.binary mon irr bd S.base o
      Q hQ t.1 ha factor t.2 ad T.jp).2.2.2.2.2 enough
    have sh := (shift S.odd S.rough S.n S.q S.p S.degree S.ppos tag S.kind req restricted
      S.binary mon irr bd S.base o Q hQ t.1 ha unit t.2 ad T.jp).2.2.1
    have lower' : floorFactor*d≤(conditioned P I).mean Z := by
      have u := mul_le_mul_of_nonneg_left flo (by norm_num : (0:ℝ)≤1/2)
      apply le_trans _ (u.trans sh)
      unfold floorFactor
      ring_nf
      rfl
    have lower : floorFactor*d≤P.mean Z := by
      have h : 0≤P.mean Z := P.mean_nonneg (fun x _=>(range S.p Q t.1 t.2 (S.base.form Q t.1) o.ask x).1)
      have hu := mul_le_mul_of_nonneg_left flo (by norm_num : (0:ℝ)≤1/2)
      have hz := hu.trans (mul_le_of_le_one_left h (by norm_num : (1/2:ℝ)≤1))
      apply le_trans _ hz
      unfold floorFactor
      ring_nf
      rfl
    have t0 := LateAuxiliaryRelativeVariance.fromReference P Z dp factorPos lower (bias M Q)
    have t1 := LateAuxiliaryRelativeVariance.acceptedReference P I Z dp factorPos lower' (bias M Q)
    have tl : F Q t≤c*P.mean (E Q t) := t0.trans_eq (by dsimp only [c,E,Z];ring)
    have tr : P.prob I*F' Q t≤c*P.mean (E Q t) := t1.trans_eq (by dsimp only [c,E,Z];ring)
    rw [df,add_zero,add_zero]
    exact ⟨tl.trans (le_add_of_nonneg_left gn),tr.trans (le_add_of_nonneg_left (mul_nonneg p0 hn))⟩
  have a := LateAuxiliaryRealizedMix.originalBound T mp F (fun Q t=>G Q t+D₀ Q t) E c
    (fun Q hQ t ht=>(points Q hQ t ht).1)
  have b := LateAuxiliaryRealizedMix.acceptedBound T mp ap F' (fun Q t=>H' Q t+D₀ Q t) E c
    (fun Q hQ t ht=>(points Q hQ t ht).2)
  change J.mean (label T F)≤J.mean (fun z=>label T G z+label T D₀ z)+c*J.mean (word T E) at a
  change K.mean (label T F')≤K.mean (fun z=>label T H' z+label T D₀ z)+c*(J.mean (word T E)/J.prob A) at b
  rw [J.mean_add] at a
  rw [K.mean_add] at b
  have small : c*η=ε/4 := by dsimp only [c,η];field_simp [factorPos.ne']
  have eC := (mul_le_mul_of_nonneg_left eJ c0).trans_eq small
  have ka : J.mean (word T E)/J.prob A≤2*η := by
    calc
      _ ≤ η/J.prob A := div_le_div_of_nonneg_right eJ ap.le
      _ ≤ η/(1/2:ℝ) := div_le_div_of_nonneg_left ηp.le (by norm_num) keep
      _ = _ := by ring
  have eK := (mul_le_mul_of_nonneg_left ka c0).trans_eq (by rw [mul_left_comm,small];ring : c*(2*η)=ε/2)
  have failR' : J.mean (label T G)≤192*coefficient*exp (-(reserve j/2)*H N) := failR
  have failA' : K.mean (label T H')≤384*coefficient*exp (-(reserve j/2)*H N) := failA
  have e0 : 0≤coefficient*exp (-(reserve j/2)*H N) :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg (by norm_num) lowerConstant_pos.le)) (exp_pos _).le
  refine ⟨a.trans ?_,b.trans ?_⟩
  · linarith only [failR',fbad,eC,massSmall,e0,(exp_pos (-FifthOwnRationalPopulation.workScale N/4)).le,ep]
  · linarith only [failA',kbad,eK,massSmall]

theorem allRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀R∈table j,Result j R ω ω0 N ε := by
  let T := (table j).toFinset
  have each : ∀R : T,∀ᶠ N : ℕ in atTop,Result j R.val ω ω0 N ε :=
    fun R=>fixed rh grh late (List.mem_toFinset.mp R.property) ω ω0 ε ep
  filter_upwards [eventually_all.mpr each] with N exactAll
  intro R row
  exact exactAll ⟨R,List.mem_toFinset.mpr row⟩

end LateAuxiliaryRealizedActual
#print axioms LateAuxiliaryRealizedActual.fixed
#print axioms LateAuxiliaryRealizedActual.allRows
