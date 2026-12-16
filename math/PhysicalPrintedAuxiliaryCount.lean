module

public import PrintedAuxiliaryCountLimit
public import PrintedAuxiliaryPrimeLaw
public import LateAuxiliaryPhysicalFibre
public import PhysicalGuardedFixedTagMoments

@[expose] public section

/-! Astra 6.2. The displayed auxiliary count on the exact original mark,
with the physical terminal branch and the actual finite tape. -/
noncomputable section
namespace PhysicalPrintedAuxiliaryCount

open Filter Real Finset IntegerInputScales FifthIncoming FiniteExpectation OriginalFieldLaw
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliarySignedScales AuxiliaryDividedAnchors
open AuxiliaryOriginalMoment (avgMono)
open AuxiliaryTaggedEnergy (labels)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open PrintedAuxiliaryDenominatorReference (weightedReference)
open PrintedAuxiliaryWeightedProjection (bias biasCap)
open SamplingPrimeAcceptedAux (Setup)
open PrintedAuxiliaryPrimeLaw (data)
open LateAuxiliaryPhysicalLaw (raw mark setup)
open LateAuxiliaryPhysicalPrimeMoments
open FifthOwnRationalPopulation (timeTop scaleTop mainRanges workScale)
open scoped Classical Topology BigOperators

set_option maxHeartbeats 8500000
set_option maxRecDepth 22000

def potential {N : ℕ} (S : Setup N) (p : ℕ) (o : Request (exponent S.row N))
    (z : PhysicalRootedLaw.Tape×ZMod S.q) : ℝ :=
  PrintedAuxiliaryCountLimit.value N S.row p S.base.form o z.1.1.1 z.1.1.2 z.2
    (PhysicalAuxiliaryCountLaw.completed z.1.2)

def count {N : ℕ} (S : Setup N) (p : ℕ) (o : Request (exponent S.row N))
    (z : PhysicalRootedLaw.Tape×ZMod S.q) : ℝ :=
  if IsUnit (z.1.1.1:ZMod N) then potential S p o z else 0

theorem capRough : ∀ᶠ N : ℕ in atTop,alphabet mainD 2048 N≤2^FifthWindowCase.topBits N := by
  filter_upwards [mainRanges,scaleTop.eventually_ge_atTop 4100,timeTop.eventually_gt_atTop 0,
    (alphabetScale mainD 2048 constants.2.2.1 (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (2048:ℝ)<2049))] with N ranges sc hp u
  have logBound:=((div_lt_iff₀ hp).mp u).le
  have lower := mul_le_mul_of_nonneg_right sc hp.le
  change 4100*H N≤workScale N at lower
  have cut : log (alphabet mainD 2048 N:ℝ)≤log ((2^FifthWindowCase.topBits N:ℕ):ℝ) := by
    push_cast
    rw [log_pow]
    linarith only [logBound,lower,ranges.1,hp]
  have p : 0<(alphabet mainD 2048 N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have z : 0<((2^FifthWindowCase.topBits N:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact Nat.cast_le.mp ((log_le_log_iff p z).mp cut)

theorem massBounds (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup N,
      let T:=data S
      let m:=PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
      1/4≤m ∧ originalMean (height d N) (fun Q r=>Raw.weight T Q r*
        (if IsUnit (Q:ZMod N) then (0:ℝ) else 1))≤2*exp (-H N) := by
  filter_upwards [PrintedAuxiliaryPrimeLaw.rawPoint 1 zero_lt_one,
    NativeAuxiliaryAcceptedGuards.nonunits rh 1 zero_lt_one,timeTop.eventually_ge_atTop 2] with N root bad large
  intro S T m
  let δ:=exp (-H N)
  have δh : δ≤1/2:=by
    dsimp only [δ]
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [large,add_one_le_exp (H N)])
  have near (Q r : ℕ) (hQ : Q∈fieldPrimes (height d N)) : |Raw.normalized T Q r-1|≤δ := by
    simpa only [one_mul] using root S Q r hQ
  have S1 : 1≤T.scale ∧ T.scale≤2 := by
    unfold LateAuxiliaryRationalTape.Setup.scale
    by_cases h : T.q=1
    · simp [h]
    · have h2 : 2≤T.q := by have q:=T.qp; omega
      have hp : 0<((T.q-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
      rw [if_neg h]
      constructor
      · exact (le_div_iff₀ hp).mpr (by simpa only [one_mul] using
          (Nat.cast_le.mpr (Nat.sub_le T.q 1) : ((T.q-1:ℕ):ℝ)≤T.q))
      · exact (div_le_iff₀ hp).mpr (by exact_mod_cast (show T.q≤2*(T.q-1) by omega))
  have rawt := Raw.rawNorm T
  have low : (1:ℝ)/2≤originalMean (height d N) (Raw.normalized T) := by
    rw [←SamplingPrimeTilt.constant _ S.env (1/2)]
    apply originalMono
    intro Q hQ r _
    linarith only [(abs_le.mp (near Q r hQ)).1,δh]
  have lo : (1:ℝ)/2≤T.scale*m := low.trans_eq rawt
  have m0 : 0≤m := by
    by_contra! neg
    have c := mul_neg_of_pos_of_neg T.scalePos neg
    linarith only [c,lo]
  have mb : (1:ℝ)/4≤m := by linarith only [lo,mul_le_mul_of_nonneg_right S1.2 m0]
  have cmp : originalMean (height d N) (fun Q r=>Raw.weight T Q r*
        (if IsUnit (Q:ZMod N) then (0:ℝ) else 1))≤
      originalMean (height d N) (fun Q _=>2*(if IsUnit (Q:ZMod N) then (0:ℝ) else 1)) := by
    apply originalMono
    intro Q hQ r _
    have w0 : 0≤Raw.weight T Q r := by
      unfold Raw.weight
      apply sum_nonneg
      intro a _
      split
      · exact Law.mean_nonneg _ (fun _ _=>by split <;> norm_num)
      · exact le_rfl
    have w2 : Raw.weight T Q r≤2 := calc
      _ ≤ T.scale*Raw.weight T Q r := le_mul_of_one_le_left w0 S1.1
      _ ≤ _ := by
        have t := (abs_le.mp (near Q r hQ)).2
        change T.scale*Raw.weight T Q r-1≤δ at t
        linarith only [t,δh]
    exact mul_le_mul_of_nonneg_right w2 (by split <;> norm_num)
  rw [originalScale] at cmp
  exact ⟨mb,cmp.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using bad) (by norm_num))⟩

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Row} (row : R∈table) (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀S : Setup N,S.row=R →
      (S.q=1 ∨ alphabet mainD a N≤S.q) →
    ∀(p : ℕ),0<p → p.Coprime S.q → requests S.row N S.q p →
      S.binary.Monic → Irreducible S.binary → S.binary.natDegree=S.n+2 →
    ∀o : Mode (parentExp S.row N) (exponent S.row N) ω ω0,
    let T:=data S
    let m:=PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    let v:=weightedReference S.row N S.q p o.ask
    let X:=count S p o.ask
    0<v ∧ 1/4≤m ∧ ∀mp : 0<m,
      (PhysicalRootedLaw.rooted (raw T) (mark T) mp).mean
        (fun z=>(X z/v-bias (height d N) z.1.1.1)^2)≤ε := by
  have delta : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  filter_upwards [PrintedAuxiliaryCountLimit.unnormalized rh grh row ω ω0 (ε/8) (by positivity),
    massBounds rh,capRough,requestCaps row,AuxiliaryFiniteTransfer.original row,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 32,
    delta.eventually (gt_mem_nhds (show 0<ε/64 by positivity))]
    with N rawCount mass cap caps transfer M32 small
  intro S eq Qcond p pp pc req mon irr bd o T m v X
  subst R
  let M:=height d N
  let b:=fun z : PhysicalRootedLaw.Tape×ZMod S.q=>bias M z.1.1.1
  have limit : alphabet mainD a N≤2^FifthWindowCase.topBits N := by
    have z : alphabet mainD a N≤alphabet mainD 2048 N := by
      unfold alphabet
      apply Nat.pow_le_pow_right (by decide)
      unfold AuxiliaryPrintedScales.bits
      apply Nat.ceil_mono
      have ha : a ≤ (2048:ℝ) := by
        norm_num [a,baseLevel,units,OneNorm.Auxiliary.base,OneNorm.Auxiliary.scale]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) constants.2.2.1.le
    exact z.trans cap
  have rough (l : ℕ) (pr : l.Prime) (h : l≤alphabet mainD a N) : ¬l∣N :=
    S.rough l pr (h.trans limit)
  have pcap := (caps S.q p S.qp pp req).2.2
  have tag : N.Coprime p := (Nat.coprime_of_dvd (fun l pr dv=>
    S.rough l pr ((Nat.le_of_dvd pp dv).trans (pcap.trans cap)))).symm
  have cond : S.q=1 ∨ S.q.Prime ∧ alphabet mainD a N≤S.q := by
    rcases Qcond with q1|h
    · exact Or.inl q1
    · exact S.kind.imp_right (fun z=>⟨z.1,h⟩)
  have baseForm := rawCount S.n S.q p S.degree pp tag pc cond req rough S.binary mon irr bd S.base o
  have pre (Q : ℕ) (t : ℕ×ZMod S.q) (ht : t∈labels S.q M Q) :
      0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=t.1) N (S.base.form Q t.1) t.2 := by
    have ad : S.q=1 ∨ admissible S.q Q t.1 t.2 := by
      rcases S.kind with e|⟨pr,_⟩
      · exact Or.inl e
      · letI : Fact S.q.Prime := ⟨pr⟩
        exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr S.qp))).trans_le
      (transfer S.n S.q Q t.1 S.degree S.cutoff S.kind (S.base.form Q t.1) t.2 ad
        (fun _=>0) (by simp)).1
  have origExact :=
    LateAuxiliaryPhysicalFibre.labels T (fun Q a s xs=>
      (PrintedAuxiliaryCountLimit.value N S.row p S.base.form o.ask Q a s
        (PhysicalAuxiliaryCountLaw.completed xs)/v-bias M Q)^2)
  have pot : PhysicalRootedLaw.count (raw T) (mark T)
      (fun z=>(potential S p o.ask z/v-b z)^2)≤ε/8 := by
    refine origExact.le.trans (?_ : _ ≤ ε/8)
    refine (avgMono (q:=S.q) (M:=M) ?_).trans baseForm.2
    intro Q _ t ht
    let F := fun x : Option (Fin (S.n+2)→ℤ)=>
      (PrintedAuxiliaryCountLimit.value N S.row p S.base.form o.ask Q t.1 t.2 x/v-bias M Q)^2
    have same := PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=t.1) N T.jp (S.base.form Q t.1) t.2
      (pre Q t ht) F
    change AuxiliaryPrintedNativeMoments.weight N S.base.form Q t*
      (PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=t.1) N T.jp (S.base.form Q t.1) t.2).mean
        (fun xs=>F (PhysicalAuxiliaryCountLaw.completed xs))≤_
    rw [same]
  obtain ⟨massL,bad⟩ := mass S
  refine ⟨baseForm.1,massL,?_⟩
  intro mp
  let badEvent := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>¬IsUnit (z.1.1.1:ZMod N)
  let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
  have hQ (z : PhysicalRootedLaw.Tape×ZMod S.q) (hz : z∈J.support) : z.1.1.1∈fieldPrimes M :=
    (mem_product.mp (mem_sigma.mp (mem_product.mp hz).1).1).1
  have bb (z) (hz : z∈J.support) : |b z|≤2 := by
    obtain ⟨bn,bc⟩ := biasCap M32 (hQ z hz)
    exact (abs_of_nonneg bn).trans_le bc
  have point := PhysicalGuardedFixedTagMoments.maskSquare (N:=N) J (fun z=>z.1.1.1)
    (potential S p o.ask) b v bb
  have pq : J.prob badEvent≤2*exp (-H N)/m := by
    unfold Law.prob
    rw [show J=PhysicalRootedLaw.rooted (raw T) (mark T) mp from rfl,PhysicalRootedLaw.mean]
    have e := Raw.integral T (fun Q _=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1)
    have eq : PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if badEvent z then (1:ℝ) else 0) =
        PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if IsUnit (z.1.1.1:ZMod N) then (0:ℝ) else 1) := by
      apply congrArg (PhysicalRootedLaw.count (raw T) (mark T))
      funext z
      by_cases h : IsUnit (z.1.1.1:ZMod N) <;> simp [badEvent,h]
    have f := eq.trans e
    have g := div_le_div_of_nonneg_right (f.le.trans bad) mp.le
    convert g using 3
    funext z
    apply @ite_congr <;> intros <;> rfl
  have pr : J.mean (fun z=>(potential S p o.ask z/v-b z)^2)≤(ε/8)/m := by
    rw [show J=PhysicalRootedLaw.rooted (raw T) (mark T) mp from rfl,PhysicalRootedLaw.mean]
    exact div_le_div_of_nonneg_right pot mp.le
  change J.mean (fun z=>(X z/v-b z)^2)≤ε
  refine point.trans ((add_le_add pr (mul_le_mul_of_nonneg_left pq (by norm_num))).trans ?_)
  calc
    _ = (ε/8+8*exp (-H N))/m := by ring
    _ ≤ ε := by
      apply (div_le_iff₀ mp).mpr
      have ml : (1:ℝ)/4≤m := massL
      have work := mul_le_mul_of_nonneg_left ml ep.le
      linarith only [small,work]

end PhysicalPrintedAuxiliaryCount
#print axioms PhysicalPrintedAuxiliaryCount.original
