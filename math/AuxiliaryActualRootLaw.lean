module

public import AuxiliaryActualRationalLaw
public import MainInternalMarked

@[expose] public section

/-! Astra 6.2. Original finite coefficient-root marking of all auxiliary
rational moments. The root likelihood is charged before any deletion. -/
noncomputable section
namespace AuxiliaryActualRootLaw
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPoints
open AuxiliaryTaggedEnergy AuxiliaryActualRationalLaw AuxiliaryOriginalMoment FifthWindowCase
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1000000

def sampler (N : ℕ) (large : 64≤N.size) : Sampler := by
  let j := N.size
  let σ := noise N
  have s : 0<σ := Nat.pow_pos (by decide)
  have b := DyadicCoefficientDraw.proposal_bounds s ((by decide : 0<64).trans_le large)
  exact ⟨j,σ,fun a=>(DyadicCoefficientDraw.weight σ j a:ℝ),DyadicCoefficientDraw.proposalSize σ j,large,
    by exact_mod_cast b.1,by exact_mod_cast b.2,fun a ha=>(DyadicCoefficientDraw.weights s ha).1,
    fun a ha=>(DyadicCoefficientDraw.weights s ha).2⟩

theorem wide (S : ℝ) (s0 : 0<S) : ∀ᶠ N : ℕ in atTop,S*H N≤sqrt (N.size:ℝ) := by
  filter_upwards [geometry,powers 2,Ltop.eventually_ge_atTop (2*S^2),scaleTop.eventually_ge_atTop 1,
    timeTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N g power l x H1 np
  have Lp : 0≤L N := (mul_nonneg (by norm_num) (sq_nonneg S)).trans l
  have xx : S^2*lam N≤rootScale N := by
    have s := mul_le_mul_of_nonneg_left g.2.2.1 (sq_nonneg S)
    have k := mul_le_mul_of_nonneg_right l Lp
    change (L N)^2≤rootScale N at power
    linarith only [s,k,power]
  have a := mul_le_mul_of_nonneg_left xx (zero_le_one.trans x)
  change rootScale N*(S^2*lam N)≤rootScale N*rootScale N at a
  have b : S^2*H N≤rootScale N*rootScale N := by
    change S^2*(rootScale N*lam N)≤_
    nlinarith only [a]
  have big := mul_le_mul_of_nonneg_right b (zero_le_one.trans H1)
  have id : rootScale N*rootScale N*H N=log (N:ℝ) := by simpa only [workScale,mul_assoc] using rootIdentity g.1 g.2.1
  rw [id] at big
  have bits := (InputDegreeScale.disparity N np).1
  have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)
  apply (le_sqrt (mul_nonneg s0.le (zero_le_one.trans H1)) (Nat.cast_nonneg _)).mpr
  nlinarith only [big,bits,h]

theorem guards : ∀ᶠ N : ℕ in atTop,∀q : ℕ,alphabet mainD a N≤q → q≤alphabet mainD 2048 N →
    2<q ∧ q≤noise N ∧ (q:ℝ)≤exp ((N.size:ℝ)^2) := by
  filter_upwards [wide 4098 (by norm_num),
    (alphabetScale mainD 2048 constants.2.2.1 (by norm_num)).eventually (gt_mem_nhds (by norm_num : (2048:ℝ)<2049)),
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    timeTop.eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N wid cap ya hp jp
  intro q low high
  have q2 := ya.trans_le low
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans q2)
  have qlog := (log_le_log q0 (Nat.cast_le.mpr high)).trans ((div_lt_iff₀ hp).mp cap).le
  have s := Nat.le_ceil (sqrt (N.size:ℝ))
  have L : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have pr := mul_le_mul_of_nonneg_left L (Nat.cast_nonneg ⌈sqrt (N.size:ℝ)⌉₊ : (0:ℝ)≤_)
  have noise0 : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qn : q≤noise N := by
    apply Nat.cast_le.mp ((log_le_log_iff q0 noise0).mp ?_)
    simp only [noise,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    linarith only [qlog,wid,s,pr]
  refine ⟨q2,qn,(log_le_log_iff q0 (exp_pos _)).mp ?_⟩
  rw [log_exp]
  have j : (1:ℝ)≤N.size := Nat.one_le_cast.mpr jp
  have z := sqrt_le_iff.mpr ⟨(Nat.cast_nonneg _ : (0:ℝ)≤N.size),le_self_pow₀ j (by decide : (2:ℕ)≠0)⟩
  nlinarith only [qlog,wid,z,le_self_pow₀ j (by decide : (2:ℕ)≠0)]

theorem avgEq {q M : ℕ} [Fact q.Prime] (g : ℕ→(ℕ×ZMod q)→ℝ) :
    avg q M g=FifthChildRationalGrid.markedMean q M (fun Q r s=>g Q (r,s)) := by
  rw [FifthChildRationalGrid.markedMeanSum]
  unfold avg
  congr 1
  apply sum_congr rfl;intro Q _
  have eqn : labels q M Q=allowedLabels q M Q := by
    ext t
    unfold labels allowedLabels
    constructor
    · intro ht
      obtain ⟨offset, unit⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨offset, sub_ne_zero.mp (isUnit_iff_ne_zero.mp unit)⟩
    · intro ht
      obtain ⟨offset, admitted⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨offset, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr admitted)⟩
  rw [eqn]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [Fact q.Prime],0<p → p.Coprime q → alphabet mainD a N≤q →
    requests r N q p → ∀(large : 64≤N.size) (n : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    let u := sampler N large
    FifthIncomingPublic.markedMean u M f (fun Q t s _=>failures q p y M V Q (t,s))≤96*exp (-(71/100:ℝ)*H N) ∧
    FifthIncomingPublic.markedMean u M f (fun Q t s _=>(count q p y M V Q (t,s))^2)≤240*(ref r N q p)^2 := by
  filter_upwards [AuxiliaryActualRationalLaw.actual rh grh row,requestCaps row,guards] with N law caps guard
  intro q p inst pp pc yq req large n f M V y u
  have qp := inst.out.pos
  have cond : q=1 ∨ q.Prime ∧ alphabet mainD a N≤q := Or.inr ⟨inst.out,yq⟩
  have g := guard q yq (caps q p qp pp req).2.1
  obtain ⟨b,h⟩ := law q p pp pc cond req
  rw [fullMoment pc] at h
  rw [avgEq] at b h
  have bad := MainInternalMarked.weighted u M f g.1 g.2.1 g.2.2
    (fun Q t s=>failures q p y M V Q (t,s)) (fun _ _ _ _ _ _=>by dsimp only [failures];split <;> norm_num)
  have mom := MainInternalMarked.weighted u M f g.1 g.2.1 g.2.2
    (fun Q t s=>(count q p y M V Q (t,s))^2) (fun _ _ _ _ _ _=>sq_nonneg _)
  refine ⟨bad.trans ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤6)).trans_eq (by ring)),
    mom.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤6)).trans_eq (by ring))⟩

end AuxiliaryActualRootLaw
#print axioms AuxiliaryActualRootLaw.actual
