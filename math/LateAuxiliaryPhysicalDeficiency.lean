module

public import LateAuxiliaryIntegratedDeficiency
public import LateAuxiliaryPhysicalFibre

@[expose] public section

/-! Astra 6.2. Deficient-fibre ratio debit under the original physical
root experiment and its exact setup restriction, for marked and unmarked
requests alike. The acceptance weight is kept until normalizing. -/
noncomputable section
namespace LateAuxiliaryPhysicalDeficiency
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryRealizedFloor
open LateAuxiliaryDeficientRatio LateAuxiliaryIntegratedDeficiency
open LateAuxiliaryPhysicalLaw LateAuxiliaryPrimeMoments
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalFieldLaw FiniteExpectation PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (weight)
open PhysicalAuxiliaryCountLaw (tape)
open PhysicalAcceptedMoments (accept)
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 29000

def originalTest {j N : ℕ} {r : Row} (S : Setup j N)
    (o : Request (exponent j r N)) (z : PhysicalRootedLaw.Tape×ZMod S.q) : ℝ :=
  failedOriginal S.p z.1.1.1 (z.1.1.2,z.2) S.data.jp (S.base.form z.1.1.1 z.1.1.2) o

def acceptedTest {j N : ℕ} {r : Row} (S : Setup j N)
    (o : Request (exponent j r N)) (z : PhysicalRootedLaw.Tape×ZMod S.q) : ℝ :=
  letI : NeZero N := ⟨S.pos.ne'⟩
  let Q := z.1.1.1
  let a := z.1.1.2
  let f := S.base.form Q a
  let P := tape (Q:=Q) (r:=a) N S.data.jp f z.2
  let A := accept (N:=N) Q a f
  bad (j:=j) (r:=r) (N:=N) S.p Q (a,z.2)*|second (conditioned P A) (hitsOnWord S.p Q a z.2 f o)-1|

private theorem compare {q M : ℕ} [NeZero q] (W G : ℕ→(ℕ×ZMod q)→ℝ)
    (w : ∀Q∈fieldPrimes M,∀t∈labels q M Q,W Q t≤3)
    (g : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤G Q t) :
    avg q M (fun Q t=>W Q t*G Q t)≤3*avg q M G := by
  have h := avgMono (q:=q) (M:=M) (f:=fun Q t=>W Q t*G Q t) (g:=fun Q t=>3*G Q t)
    (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (w Q hQ t ht) (g Q hQ t ht))
  rwa [avgScale] at h

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀S : Setup j N,S.row=r →
      S.p.Coprime S.q → N.Coprime S.p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      S.binary.Monic → Irreducible S.binary → S.binary.natDegree=S.n+2 →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let T := S.data
      let m := PhysicalRootedLaw.count (LateAuxiliaryPhysicalLaw.raw T) (mark T) (fun _=>1)
      1/4≤m ∧ ∀mp : 0<m,
      let J := PhysicalRootedLaw.rooted (LateAuxiliaryPhysicalLaw.raw T) (mark T) mp
      let A := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>setup T z.1
      let K := conditioned J A
      1/2≤J.prob A ∧
      J.mean (originalTest S o.ask)≤192*coefficient*exp (-(reserve j/2)*H N) ∧
      K.mean (acceptedTest S o.ask)≤384*coefficient*exp (-(reserve j/2)*H N) := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryIntegratedDeficiency.raw rh grh late row ω ω0,
    LateAuxiliaryIntegratedDeficiency.rawAccepted rh grh late row ω ω0,
    LateAuxiliaryPhysicalPrimeMoments.setupRate rh late 1 (by norm_num),
    LateAuxiliaryPhysicalPrimeMoments.rawError late 1 (by norm_num),
    LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2,
    timeTop.eventually_ge_atTop 1]
    with N first later rate flat law caps qmin H1
  intro S rr pq tag rough mon irr bd o T m
  letI : NeZero N := ⟨S.pos.ne'⟩
  have req : requests j r N S.q S.p := rr ▸ S.request
  have qc := (caps S.q S.p S.qp S.ppos req).2.1
  have qKind : S.q=1 ∨ S.q.Prime ∧ 2<S.q := S.kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  let b := originalMean (fieldHeight j N) (LateAuxiliaryPhysicalPrimeMoments.Raw.normalized T)
  have bm : b=T.scale*m := LateAuxiliaryPhysicalPrimeMoments.Raw.rawNorm T
  have bdiff : |b-1|≤exp (-(1*H N)) := flat S
  have half : exp (-(1*H N))≤1/2 := by
    rw [one_mul,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [H1,add_one_le_exp (H N)])
  have bL : 1/2≤b := by linarith only [(abs_le.mp bdiff).1,half]
  have scaleCap : T.scale≤2 := by
    unfold LateAuxiliaryRationalTape.Setup.scale
    change (if S.q=1 then 1 else (S.q:ℝ)/((S.q-1:ℕ):ℝ))≤2
    split
    · norm_num
    · have h : 2≤S.q := by have p:=S.qp;omega
      have h0 : 0<(S.q-1:ℕ) := by omega
      apply (div_le_iff₀ (Nat.cast_pos.mpr h0)).mpr
      exact_mod_cast (show S.q≤2*(S.q-1) by omega)
  have rates := rate S
  have mL : 1/4≤m := by
    have h := mul_le_mul_of_nonneg_right scaleCap rates.1.le
    linarith only [bL,bm,h]
  refine ⟨mL,?_⟩
  intro mp J A K
  have keep := (rates.2.2 mp).1
  have cap (Q : ℕ) (_hQ : Q∈fieldPrimes (fieldHeight j N))
      (t : ℕ×ZMod S.q) (ht : t∈labels S.q (fieldHeight j N) Q) : weight N S.base.form Q t≤3 := by
    have ad : S.q=1 ∨ admissible S.q Q t.1 t.2 := by
      rcases S.kind with e|⟨pr,_⟩
      · exact Or.inl e
      · letI : Fact S.q.Prime := ⟨pr⟩
        exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
    exact (law S.n S.q Q t.1 S.degree qc qKind (S.base.form Q t.1) t.2 ad (fun _=>0) (by simp)).2.1
  refine ⟨keep,?_,?_⟩
  · have h := first S.n S.q S.p S.degree S.ppos pq tag S.kind req rough S.binary mon irr bd S.base o T.jp
    let G := fun Q (t : ℕ×ZMod S.q)=>failedOriginal S.p Q t T.jp (S.base.form Q t.1) o.ask
    have gn (Q : ℕ) (_hQ : Q∈fieldPrimes (fieldHeight j N))
        (t : ℕ×ZMod S.q) (_ht : t∈labels S.q (fieldHeight j N) Q) : 0≤G Q t := by
      dsimp only [G,failedOriginal]
      exact mul_nonneg (by unfold bad AuxiliaryActualRationalLaw.failures;split <;> norm_num) (abs_nonneg _)
    have b := (compare (weight N S.base.form) G cap gn).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    have eq := LateAuxiliaryPhysicalFibre.labels T (fun Q a s _=>G Q (a,s))
    simp only [Law.mean_const] at eq
    change J.mean (fun z=>G z.1.1.1 (z.1.1.2,z.2))≤_
    rw [show J.mean (fun z=>G z.1.1.1 (z.1.1.2,z.2))=_ from PhysicalRootedLaw.mean _ _ mp _,eq]
    apply (div_le_iff₀ mp).mpr
    have c0 : 0≤coefficient := by unfold coefficient;exact add_nonneg zero_le_one (div_nonneg (by norm_num) AuxiliaryPrintedNativeMoments.lowerConstant_pos.le)
    have debt := mul_le_mul_of_nonneg_right mL
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤192) c0) (exp_pos (-(reserve j/2)*H N)).le)
    exact b.trans (by linarith only [debt])
  · have h := later S.odd S.rough S.n S.q S.p S.degree S.ppos pq tag S.kind req rough S.binary mon irr bd S.base o T.jp
    let G := fun Q (t : ℕ×ZMod S.q)=>failedAccepted S.p Q t T.jp (S.base.form Q t.1) o.ask
    have gn (Q : ℕ) (_hQ : Q∈fieldPrimes (fieldHeight j N))
        (t : ℕ×ZMod S.q) (_ht : t∈labels S.q (fieldHeight j N) Q) : 0≤G Q t := by
      dsimp only [G,failedAccepted]
      have p := (tape (Q:=Q) (r:=t.1) N T.jp (S.base.form Q t.1) t.2).mean_nonneg
        (f:=fun xs=>if accept (N:=N) Q t.1 (S.base.form Q t.1) xs then 1 else 0)
        (fun xs _=>by split <;> norm_num)
      exact mul_nonneg (by unfold bad AuxiliaryActualRationalLaw.failures;split <;> norm_num)
        (mul_nonneg p (abs_nonneg _))
    have bound := (compare (weight N S.base.form) G cap gn).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    let M₀ := PhysicalRootedLaw.count (LateAuxiliaryPhysicalLaw.raw T) (mark T) (fun z=>if A z then 1 else 0)
    have id : J.prob A=M₀/m := PhysicalRootedLaw.mean _ _ mp _
    have M8 : 1/8≤M₀ := by
      have w := (le_div_iff₀ mp).mp (id ▸ keep)
      linarith only [w,mL]
    have M0 : 0<M₀ := (by norm_num : (0:ℝ)<1/8).trans_le M8
    have eq := LateAuxiliaryPhysicalFibre.labels T (fun Q a s xs=>
      if accept (N:=N) Q a (S.base.form Q a) xs then
        acceptedTest S o.ask ⟨⟨(Q,a),xs⟩,s⟩ else 0)
    have e : PhysicalRootedLaw.count (LateAuxiliaryPhysicalLaw.raw T) (mark T)
        (fun z=>if A z then acceptedTest S o.ask z else 0)=avg S.q T.height (fun Q t=>weight N T.f Q t*G Q t) := by
      apply eq.trans
      apply congrArg (avg S.q T.height)
      funext Q t
      congr 1
      let f := S.base.form Q t.1
      let P := tape (Q:=Q) (r:=t.1) N T.jp f t.2
      let B := accept (N:=N) Q t.1 f
      let X := hitsOnWord S.p Q t.1 t.2 f o.ask
      let Y := |second (conditioned P B) X-1|
      let Z := bad (j:=j) (r:=r) (N:=N) S.p Q t
      change P.mean (fun xs=>if B xs then Z*Y else 0)=Z*(P.prob B*Y)
      have eqf : (fun xs=>if B xs then Z*Y else 0)=fun xs=>(Z*Y)*(if B xs then 1 else 0) := by
        funext xs
        split <;> simp
      rw [eqf,P.mean_scale]
      change (Z*Y)*P.prob B=_
      ring
    rw [show K.mean (acceptedTest S o.ask)=_ from PhysicalRootedLaw.accepted _ _ mp (setup T) M0 _,e]
    apply (div_le_iff₀ M0).mpr
    have c0 : 0≤coefficient := by unfold coefficient;exact add_nonneg zero_le_one (div_nonneg (by norm_num) AuxiliaryPrintedNativeMoments.lowerConstant_pos.le)
    have debt := mul_le_mul_of_nonneg_right M8
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤384) c0) (exp_pos (-(reserve j/2)*H N)).le)
    exact bound.trans (by linarith only [debt])

end LateAuxiliaryPhysicalDeficiency
#print axioms LateAuxiliaryPhysicalDeficiency.actual
