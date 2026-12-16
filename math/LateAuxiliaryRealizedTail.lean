module

public import LateAuxiliaryTailAtFibre
public import LateAuxiliaryRealizedActual
import all AuxiliaryPrintedNativeMoments
import all PhysicalLateAuxiliaryJointMoments

@[expose] public section

/-! Astra 6.2. The half-tail at the realized raw and accepted means on
the original physical late auxiliary word, including empty fibres. -/
noncomputable section
namespace LateAuxiliaryRealizedTail
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryProjectionReference LateAuxiliaryRealizedFloor LateAuxiliaryPhysicalSignedSquare
open LateAuxiliaryPhysicalLaw LateAuxiliaryPrimeMoments
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalFieldLaw FiniteExpectation PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (weight lowerConstant lowerConstant_pos)
open LateAuxiliaryRealizedMix (label word fibre guard)
open scoped Topology Classical BigOperators
open private baseLe from PhysicalLateAuxiliaryJointMoments
open private admissibleLabel from AuxiliaryPrintedNativeMoments
set_option maxHeartbeats 18000000
set_option maxRecDepth 36000

def originalFail {j N : ℕ} (S : Setup j N) (o : Request (exponent j S.row N))
    (fraction : ℝ) (z : PhysicalRootedLaw.Tape×ZMod S.q) : Prop :=
  let Q := z.1.1.1
  let t := (z.1.1.2,z.2)
  let P := fibre S.data Q t
  let Z := hitsOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o
  FiniteRealizedTail.failure fraction (P.mean Z) (Z z.1.2)

def acceptedFail {j N : ℕ} (S : Setup j N) (o : Request (exponent j S.row N))
    (z : PhysicalRootedLaw.Tape×ZMod S.q) : Prop :=
  let Q := z.1.1.1
  let t := (z.1.1.2,z.2)
  let P := fibre S.data Q t
  let Z := hitsOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o
  FiniteRealizedTail.failure (1/2) ((conditioned P (guard S.data Q t)).mean Z) (Z z.1.2)

def BoundResult (j : ℕ) (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) (price : ℝ) : Prop :=
  ∀ (S : Setup j N),S.row=R → S.p.Coprime S.q →
    Irreducible S.binary → S.binary.Monic → S.binary.natDegree=S.n+2 →
    ∀o : Mode (parentExp j S.row N) (exponent j S.row N) ω ω0,
    let T := S.data
    let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    0<m ∧ ∀mp : 0<m,
      let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let K := conditioned J (fun z=>setup T z.1)
      J.prob (originalFail S o.ask (1/2))≤price ∧
      K.prob (acceptedFail S o.ask)≤price

abbrev Result (j : ℕ) (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) : Prop :=
  BoundResult j R ω ω0 N ((D N)^(-3*B N))

def charged (N : ℕ) : ℝ := (2*(LateAuxiliaryTailAtFibre.residualPrice+5))*(D N)^(-7*B N)

private theorem shiftSmall : ∀ᶠ N : ℕ in atTop,LateAuxiliaryAcceptedFloor.relative N≤1/9 := by
  have ap := lowerConstant_pos
  filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log (36/lowerConstant))] with N h
  have high : 36/lowerConstant≤exp (H N) :=
    (exp_log (div_pos (by norm_num) ap)).symm.le.trans (exp_le_exp.mpr h)
  rw [LateAuxiliaryAcceptedFloor.relative,exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  have e := mul_le_mul_of_nonneg_left high (by norm_num : (0:ℝ)≤1/9)
  convert e using 1;ring

theorem fixedPriced (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,BoundResult j R ω ω0 N (charged N) := by
  have C0 : 0≤LateAuxiliaryTailAtFibre.residualPrice := mul_nonneg (by norm_num) (sq_nonneg _)
  have rpos := half_pos (LateAuxiliaryRows.reservePos j)
  filter_upwards [LateAuxiliaryTailAtFibre.original rh grh late row ω ω0,
    LateAuxiliaryPhysicalSignedSquare.original rh grh late row ω ω0,
    LateAuxiliaryPhysicalDeficiency.actual rh grh late row ω ω0,
    LateAuxiliaryAcceptedFloor.shift rh grh late row ω ω0,shiftSmall,
    LateAuxiliaryDeficientFibre.prospective rh grh late row,
    LateAuxiliaryWeightedProjection.mLower rh late row,LateAuxiliaryBadField.prospective rh late,
    LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD])
      (scalePos late R).1).eventually_gt_atTop 2,
    LateAuxiliaryRates.expPrice 384 0 (reserve j/2) (by norm_num) (by norm_num) rpos,
    LateAuxiliaryRates.expPrice 24 0 (1/4) (by norm_num) (by norm_num) (by norm_num),
    FifthOwnRationalPopulation.scaleTop.eventually_ge_atTop 1,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    geometry] with N localTail signed deficiency shift shr rare mLower bad room law caps qmin rarePrice badPrice W1 H0 geo
  intro S eq pq irr mon bd o T rootMass
  subst R
  letI : NeZero N := ⟨S.pos.ne'⟩
  have top := (room (baseCut j N) (Nat.pow_pos (by decide)) (baseLe late N)).2.2.2.1
  have rough : ∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N :=
    fun l p small=>S.rough l p (small.trans top)
  have req := S.request
  obtain ⟨_,qY,pY⟩ := caps S.q S.p S.qp S.ppos req
  have ptop := (room S.p S.ppos pY).2.2.2.1
  have tag : N.Coprime S.p := (Nat.coprime_of_dvd (fun l pr dv=>
    S.rough l pr ((Nat.le_of_dvd S.ppos dv).trans ptop))).symm
  have fail := deficiency S rfl pq tag rough mon irr bd o
  have mp : 0<rootMass := (by norm_num : (0:ℝ)<1/4).trans_le fail.1
  refine ⟨mp,?_⟩
  intro mp J K
  let A := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>setup T z.1
  have keep := (fail.2 mp).1
  let d := weightedReference S.q S.p o.ask
  let m := reference j S.row N S.q S.p
  let M := fieldHeight j N
  let V := widthAt j S.row N
  let y := baseCut j N
  let P := fun Q t=>fibre T Q t
  let I := fun Q t=>guard T Q t
  let Z := fun Q (t : ℕ×ZMod S.q)=>hitsOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o.ask
  let G := fun Q (t : ℕ×ZMod S.q) xs=>FiniteRealizedTail.failure (1/3) ((P Q t).mean (Z Q t)) (Z Q t xs)
  let G' := fun Q (t : ℕ×ZMod S.q) xs=>
    FiniteRealizedTail.failure (1/2) ((conditioned (P Q t) (I Q t)).mean (Z Q t)) (Z Q t xs)
  let D₀ := fun (Q : ℕ) (_t : ℕ×ZMod S.q)=>LateAuxiliaryBadField.test N Q
  let D₁ := fun Q (t : ℕ×ZMod S.q)=>LateAuxiliaryIntegratedDeficiency.bad (j:=j) (r:=S.row) (N:=N) S.p Q t
  let E := fun Q (t : ℕ×ZMod S.q) xs=>(signedOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o.ask xs/d)^2
  let L := (D N)^(-7*B N)
  have z0 : 0≤L := rpow_nonneg (zero_le_one.trans geo.1) _
  have sE : J.mean (word T E)≤L :=
    (signed S rfl pq tag rough irr mon bd o mp ((by norm_num : (1:ℝ)/8≤1/4).trans fail.1)).2
  have qKind : S.q=1 ∨ S.q.Prime ∧ 2<S.q := S.kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have prior (Q : ℕ) (_hQ : Q∈fieldPrimes M) (t : ℕ×ZMod S.q) (ht : t∈labels S.q M Q) : weight N T.f Q t≤3 :=
    (law S.n S.q Q t.1 S.degree qY qKind (T.f Q t.1) t.2 (admissibleLabel (S.kind.imp_right And.left) ht)
      (fun _=>0) (by simp)).2.1
  have test (F : ℕ→(ℕ×ZMod S.q)→ℝ) (nn : ∀Q∈fieldPrimes M,∀t∈labels S.q M Q,0≤F Q t)
      {b : ℝ} (b0 : 0≤b) (small : avg S.q M F≤b) : J.mean (label T F)≤24*b := by
    erw [LateAuxiliaryRealizedMix.meanLabel T mp]
    have e := avgMono (q:=S.q) (M:=M) (f:=fun Q t=>weight N T.f Q t*F Q t) (g:=fun Q t=>3*F Q t)
      (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (prior Q hQ t ht) (nn Q hQ t ht))
    rw [avgScale] at e
    apply (div_le_iff₀ mp).mpr
    exact (e.trans (mul_le_mul_of_nonneg_left small (by norm_num))).trans (by
      have u := mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ)/8≤1/4).trans fail.1)
        (mul_nonneg (by norm_num : (0:ℝ)≤24) b0)
      linarith only [u])
  have D₀pos (Q : ℕ) (t : ℕ×ZMod S.q) : 0≤D₀ Q t := by dsimp only [D₀,LateAuxiliaryBadField.test];split <;> norm_num
  have D₁pos (Q : ℕ) (t : ℕ×ZMod S.q) : 0≤D₁ Q t := by
    dsimp only [D₁,LateAuxiliaryIntegratedDeficiency.bad,AuxiliaryActualRationalLaw.failures];split <;> norm_num
  have J0 := test D₀ (fun Q _ t _=>D₀pos Q t) (exp_pos _).le (bad S.q)
  have J1 := test D₁ (fun Q _ t _=>D₁pos Q t) (mul_nonneg (by norm_num) (div_nonneg (exp_pos _).le
    ((exp_pos _).trans_le (mLower S.q S.p S.ppos S.kind req)).le)) (rare S.q S.p S.ppos pq S.kind req)
  have mL : exp (reserve j*H N)≤m := mLower S.q S.p S.ppos S.kind req
  have J1' : J.mean (label T D₁)≤384*exp (-(reserve j/2)*H N) := by
    have e := div_le_div_of_nonneg_left (exp_pos ((reserve j/2)*H N)).le (exp_pos (reserve j*H N)) mL
    rw [←exp_sub,show reserve j/2*H N-reserve j*H N=-(reserve j/2)*H N by ring] at e
    exact J1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤16)) (by norm_num : (0:ℝ)≤24)).trans_eq (by ring))
  simp only [rpow_zero,mul_one] at rarePrice badPrice
  have wH : H N≤FifthOwnRationalPopulation.workScale N := le_mul_of_one_le_left H0.le W1
  have wprice : exp (-FifthOwnRationalPopulation.workScale N/4)≤exp (-(1/4:ℝ)*H N) :=
    exp_le_exp.mpr (by linarith only [wH])
  have zbad := J0.trans ((mul_le_mul_of_nonneg_left wprice (by norm_num)).trans badPrice)
  have zrare := J1'.trans rarePrice
  have rareSuff (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod S.q) (ht : t∈labels S.q M Q) :
      (P Q t).prob (G Q t)≤D₀ Q t+D₁ Q t+3*L+LateAuxiliaryTailAtFibre.residualPrice*(P Q t).mean (E Q t) := by
    have e0 : 0≤LateAuxiliaryTailAtFibre.residualPrice*(P Q t).mean (E Q t) := mul_nonneg C0
      ((P Q t).mean_nonneg (fun _ _=>sq_nonneg _))
    have p1 : (P Q t).prob (G Q t)≤1 :=
      ((P Q t).mono (g:=fun _=>1) (fun x _=>by change (if G Q t x then 1 else 0)≤(1:ℝ);split <;> norm_num)).trans_eq
        ((P Q t).mean_const 1)
    by_cases bad : Q∣N
    · have f : D₀ Q t=1 := if_pos bad
      rw [f]
      exact p1.trans (by linarith only [D₁pos Q t,z0,e0])
    have f : D₀ Q t=0 := if_neg bad
    let n := count S.q S.p y M V Q t
    by_cases lack : n<m/2
    · have g : D₁ Q t=1 := if_pos lack
      rw [f,g]
      exact p1.trans (by linarith only [z0,e0])
    have u := localTail S.n S.q S.p S.degree S.ppos S.kind req S.binary S.base o Q hQ t.1
      (mem_product.mp (mem_filter.mp ht).1).1 bad t.2 (admissibleLabel (S.kind.imp_right And.left) ht)
      T.jp (le_of_not_gt lack)
    rw [f,zero_add]
    have u' : (P Q t).prob (G Q t) ≤
        3*L+LateAuxiliaryTailAtFibre.residualPrice*(P Q t).mean (E Q t) := u
    exact u'.trans (by
      rw [add_assoc]
      exact le_add_of_nonneg_left (D₁pos Q t))
  have third : J.prob (originalFail S o.ask (1/3))≤(LateAuxiliaryTailAtFibre.residualPrice+5)*L := by
    let F := fun Q t=>(P Q t).prob (G Q t)
    have dis : J.prob (originalFail S o.ask (1/3))=J.mean (label T F) := by
      change J.mean (word T (fun Q t xs=>if G Q t xs then 1 else 0))=_
      rw [LateAuxiliaryRealizedMix.meanWord T mp,LateAuxiliaryRealizedMix.meanLabel T mp]
      rfl
    rw [dis]
    have u := LateAuxiliaryRealizedMix.originalBound T mp F
      (fun Q t=>D₀ Q t+D₁ Q t+3*L) E LateAuxiliaryTailAtFibre.residualPrice rareSuff
    change _≤J.mean (fun z=>(label T D₀ z+label T D₁ z)+3*L)+_ at u
    rw [J.mean_add,J.mean_add,J.mean_const] at u
    have e := mul_le_mul_of_nonneg_left sE C0
    exact u.trans (by linarith only [zbad,zrare,e])
  have one : J.prob (originalFail S o.ask (1/2))≤J.prob (originalFail S o.ask (1/3)) := by
    apply J.prob_mono
    intro z _ fail
    let Q := z.1.1.1
    let t := (z.1.1.2,z.2)
    let μ := (P Q t).mean (Z Q t)
    change μ=0 ∨ (1/2:ℝ)*μ< |Z Q t z.1.2-μ| at fail
    change μ=0 ∨ (1/3:ℝ)*μ< |Z Q t z.1.2-μ|
    rcases fail with f|f
    · exact Or.inl f
    · have m0 : 0≤μ := (P Q t).mean_nonneg (fun x _=>(range S.p Q t.1 t.2 (S.base.form Q t.1) o.ask x).1)
      exact Or.inr (by linarith only [f,m0])
  have accumulated : J.prob A*K.prob (acceptedFail S o.ask)≤J.prob (originalFail S o.ask (1/3)) := by
    let F := fun Q t xs=>if I Q t xs then (if G' Q t xs then (1:ℝ) else 0) else 0
    let F₀ := fun Q t xs=>if G Q t xs then (1:ℝ) else 0
    change J.prob A*(conditioned J A).mean (fun z=>if acceptedFail S o.ask z then 1 else 0)≤_
    erw [conditionalIntegral]
    change J.mean (word T F)≤J.mean (word T F₀)
    erw [LateAuxiliaryRealizedMix.meanWord T mp,LateAuxiliaryRealizedMix.meanWord T mp]
    apply div_le_div_of_nonneg_right _ mp.le
    apply avgMono
    intro Q hQ t ht
    apply mul_le_mul_of_nonneg_left _ (LateAuxiliaryRealizedMix.weightNonneg T Q t)
    by_cases bad : Q∣N
    · have hZ (xs : List (Option ℤ)) : Z Q t xs=0 :=
        guardedZero S.p Q t.1 t.2 (S.base.form Q t.1) o.ask xs bad
      have mZ : (P Q t).mean (Z Q t)=0 :=
        ((P Q t).congr (g:=fun _=>0) (fun xs _=>hZ xs)).trans ((P Q t).mean_const 0)
      have e : (P Q t).mean (F₀ Q t)=1 := by
        dsimp only [F₀,G,FiniteRealizedTail.failure]
        simp only [mZ,eq_self_iff_true,true_or,if_true,Law.mean_const]
      rw [e]
      exact ((P Q t).mono (g:=fun _=>1) (fun xs _=>by dsimp only [F];split <;> first | split <;> norm_num | norm_num)).trans_eq
        ((P Q t).mean_const 1)
    have ha := (mem_product.mp (mem_filter.mp ht).1).1
    have ad := admissibleLabel (S.kind.imp_right And.left) ht
    have unit := (ZMod.isUnit_iff_coprime Q N).mpr ((fieldPrimeData hQ).1.coprime_iff_not_dvd.mpr bad)
    have sh := (shift S.odd S.rough S.n S.q S.p S.degree S.ppos tag S.kind req rough
      S.binary mon irr bd S.base o Q hQ t.1 ha unit t.2 ad T.jp).2.1
    have μ0 := (P Q t).mean_nonneg (fun x _=>(range S.p Q t.1 t.2 (S.base.form Q t.1) o.ask x).1)
    have close : |(conditioned (P Q t) (I Q t)).mean (Z Q t)-(P Q t).mean (Z Q t)|≤(P Q t).mean (Z Q t)/9 :=
      sh.trans ((mul_le_mul_of_nonneg_right shr μ0).trans_eq (by ring!))
    change (P Q t).mean (OriginalFieldLaw.keep (I Q t) (fun xs=>if G' Q t xs then 1 else 0))≤(P Q t).prob (G Q t)
    rw [←conditionalIntegral]
    exact FiniteRealizedTail.accepted (P Q t) (I Q t) (Z Q t) μ0 close
  have c0 : 0≤(LateAuxiliaryTailAtFibre.residualPrice+5)*L := mul_nonneg (add_nonneg C0 (by norm_num)) z0
  have rawcap : (LateAuxiliaryTailAtFibre.residualPrice+5)*L≤charged N := by
    change (LateAuxiliaryTailAtFibre.residualPrice+5)*L≤(2*(LateAuxiliaryTailAtFibre.residualPrice+5))*L
    rw [mul_assoc]
    exact le_mul_of_one_le_left c0 (by norm_num)
  have Kcap : K.prob (acceptedFail S o.ask)≤(2*(LateAuxiliaryTailAtFibre.residualPrice+5))*L := by
    have k0 := K.mean_nonneg (f:=fun z=>if acceptedFail S o.ask z then 1 else 0) (fun z _=>by split <;> norm_num)
    change 0≤K.prob (acceptedFail S o.ask) at k0
    have lower := mul_le_mul_of_nonneg_right keep k0
    have upper := accumulated.trans third
    linarith only [lower,upper]
  exact ⟨one.trans (third.trans rawcap),Kcap⟩

private theorem chargeSmall : ∀ᶠ N : ℕ in atTop,charged N≤(D N)^(-3*B N) := by
  filter_upwards [Dtop.eventually_ge_atTop (2*(LateAuxiliaryTailAtFibre.residualPrice+5)),
    IntegerInputScales.schedule 0,geometry] with N large scales geo
  have b := scales.2.2.2.2.1
  have dp := zero_lt_one.trans_le geo.1
  calc
    charged N ≤ D N*(D N)^(-7*B N) := mul_le_mul_of_nonneg_right large (rpow_nonneg dp.le _)
    _ = (D N)^(-7*B N+1) := by
      conv_lhs =>
        arg 1
        rw [←rpow_one (D N)]
      rw [←rpow_add dp]
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [b])

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,Result j R ω ω0 N := by
  filter_upwards [fixedPriced rh grh late row ω ω0,chargeSmall] with N exactRow small
  intro S eq pq irr mon d o
  obtain ⟨mp,branch⟩ := exactRow S eq pq irr mon d o
  refine ⟨mp,fun rootPos=>?_⟩
  exact ⟨(branch rootPos).1.trans small,(branch rootPos).2.trans small⟩

theorem allRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀R∈table j,Result j R ω ω0 N := by
  let T := (table j).toFinset
  have each : ∀R : T,∀ᶠ N : ℕ in atTop,Result j R.val ω ω0 N :=
    fun R=>fixed rh grh late (List.mem_toFinset.mp R.property) ω ω0
  filter_upwards [eventually_all.mpr each] with N exactAll
  intro R row
  exact exactAll ⟨R,List.mem_toFinset.mpr row⟩

theorem allRowsPriced (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀R∈table j,BoundResult j R ω ω0 N (charged N) := by
  let T := (table j).toFinset
  have each : ∀R : T,∀ᶠ N : ℕ in atTop,BoundResult j R.val ω ω0 N (charged N) :=
    fun R=>fixedPriced rh grh late (List.mem_toFinset.mp R.property) ω ω0
  filter_upwards [eventually_all.mpr each] with N exactAll
  intro R row
  exact exactAll ⟨R,List.mem_toFinset.mpr row⟩

end LateAuxiliaryRealizedTail
#print axioms LateAuxiliaryRealizedTail.fixedPriced
#print axioms LateAuxiliaryRealizedTail.allRowsPriced
#print axioms LateAuxiliaryRealizedTail.fixed
#print axioms LateAuxiliaryRealizedTail.allRows
