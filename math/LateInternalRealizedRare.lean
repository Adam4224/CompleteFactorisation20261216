module

public import LateInternalProjectionSharp
public import LateInternalProfile
public import LateInternalProjectionAllowance
public import NativeLateMainRare
import all NativeLateMainRare

@[expose] public section

/-! Astra 6.2. Exact physical population deficiencies under the original and
setup-accepted internal finite laws, including the field proper-factor branch. -/
noncomputable section
namespace LateInternalRealizedRare
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (timeTop)
open LateInternalProfile (eligible)
open LateInternalGeometry (lower)
open NativeLateMainSchedule (width)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainRootTape (originalSampler)
open FifthIncomingPublic (markedMean BaseFamily)
open PhysicalAcceptedMoments (accept)
open MainPrivateGenusLimit (Rough)
open FiniteExpectation OriginalFieldLaw
open private prospectiveNonunit nonunitFlag from NativeLateMainRare
open scoped Classical BigOperators Topology
set_option maxHeartbeats 8500000
set_option maxRecDepth 23000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def scarcity (k N e q Q r : ℕ) (t : ZMod q) : Prop :=
  ((childBox q (y N) (M N) (width k N e) Q r t).card:ℝ)<childReference q (y N) (M N) (width k N e)/2

def rare (k N e q Q r : ℕ) (t : ZMod q) : Prop :=
  ¬IsUnit (Q:ZMod N) ∨ scarcity k N e q Q r t

theorem prospective {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀q : Incoming k N,q.val≤2^e →
    FifthChildRationalGrid.markedMean q.val (M N)
      (fun Q r t=>if scarcity k N e q.val Q r t then (1:ℝ) else 0)≤exp (-(969/1000:ℝ)*H N) := by
  obtain ⟨C,C0,data⟩ := deficientProbability grh
  filter_upwards [LateInternalProjectionAllowance.allowances late rh C0,LateInternalProjectionPrices.sizes late,
    LateInternalProjectionSharp.residual late rh,LateInternalRational.referenceFloor late rh,
    FifthIncomingPooledBudget.parentDenominatorLower rh,timeTop.eventually_ge_atTop 1] with
    N allow gd res ref many h1
  intro e eligibleAt qa qc
  let q := qa.val
  let V := width k N e
  letI : Fact q.Prime := ⟨(incomingData qa).1⟩
  have qp : q.Prime := (incomingData qa).1
  have lo : (2:ℕ)^lower k N≤q := (incomingData qa).2.1.le
  obtain ⟨_,_,_,a,b,c,_⟩ := gd e q eligibleAt.1 eligibleAt.2 qp.pos qc
  have mp := (exp_pos _).trans_le (ref e q eligibleAt.1 eligibleAt.2 qp lo qc)
  have jlog : log (1:ℝ)≤H N/1000 := by rw [log_one];linarith only [h1]
  have al := allow e q eligibleAt.1 eligibleAt.2 qp lo qc 1 zero_lt_one jlog
  simp only [one_pow,mul_one] at al
  have debit := (data q (y N) (M N) V ((by decide : 0<32).trans_le many.1) a b c many.2.2.1 mp al).trans
    (res e q eligibleAt.1 eligibleAt.2 qp lo qc)
  refine le_trans ?_ debit
  unfold FifthChildRationalGrid.markedMean badProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply originalMono
  intro Q hQ r hr
  unfold badCount
  rw [show ((((univ : Finset (ZMod q)).filter (deficient q (y N) (M N) V Q r)).card):ℝ)=
      ∑_t∈(univ : Finset (ZMod q)).filter (deficient q (y N) (M N) V Q r),(1:ℝ) by simp]
  rw [Finset.sum_filter]
  refine sum_le_sum (fun t _=>?_ )
  change (if admissible q Q r t then if scarcity k N e q Q r t then (1:ℝ) else 0 else 0)≤_
  by_cases ad : admissible q Q r t
  · have eql := childBoxCount (y:=y N) (V:=V) hQ hr t ad
    rw [if_pos ad]
    unfold scarcity deficient
    rw [eql]
    simp only [ad,true_and]
    exact le_rfl
  · simp only [ad,if_false,deficient,false_and,le_rfl]

theorem normalized {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀[NeZero N],Odd N → Rough N →
      ∀q : Incoming k N,q.val≤2^e →
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
      (large : 64≤N.size) (env : 0<envSize (M N)),
    let P := NativeLateMainJointLaw.law k N (M N) (n+2) large env
    let R := PhysicalRootedLaw.mark (q:=q.val) base.form
    let mass := PhysicalRootedLaw.count P R (fun _=>1)
    0<mass ∧ ∀mp : 0<mass,
      let J := PhysicalRootedLaw.rooted P R mp
      let A := fun z : PhysicalRootedLaw.Tape×ZMod q.val=>NativeLateMainJointLaw.accepted (N:=N) base.form z.1
      let F := fun z : PhysicalRootedLaw.Tape×ZMod q.val=>rare k N e q.val z.1.1.1 z.1.1.2 z.2
      1/2≤J.prob A ∧ J.prob F≤48*exp (-(969/1000:ℝ)*H N) ∧
        (conditioned J A).prob F≤96*exp (-(969/1000:ℝ)*H N) := by
  filter_upwards [NativeLateMainJointLaw.massBounds late rh,NativeLateMainMark.original late rh,prospective late rh grh,
    PhysicalRationalNonunit.original rh (969/1000) (by norm_num)] with N joint mark rareAt nonunit
  intro e eligibleAt nz odd rough q qY n d B₂ base large env P R mass
  let f := base.form
  let Jdata := joint odd rough n d q base large env
  have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le Jdata.1
  refine ⟨mp,?_⟩
  intro mp J A F
  let t := fun Q r (x : ZMod q.val)=>if rare k N e q.val Q r x then (1:ℝ) else 0
  let t₀ := fun (Q _r : ℕ) (_x : ZMod q.val)=>nonunitFlag N Q
  let t₁ := fun Q r (x : ZMod q.val)=>if scarcity k N e q.val Q r x then (1:ℝ) else 0
  have rel := FifthChildRationalGrid.markedMono q.val (M N) t (fun Q r x=>t₀ Q r x+t₁ Q r x)
    (fun Q _ r _ x _=>by
      by_cases h0 : IsUnit (Q:ZMod N) <;>
      by_cases h1 : scarcity k N e q.val Q r x <;>
      simp [t,t₀,t₁,rare,nonunitFlag,h0,h1])
  rw [FifthChildRationalGrid.markedAdd] at rel
  have b := rel.trans (add_le_add
    ((prospectiveNonunit (q:=q.val) (M:=M N) (N:=N)).trans nonunit)
    (rareAt e eligibleAt q qY))
  let X := fun Q r x (_xs : List (Option ℤ))=>t Q r x
  have sum := (mark n d q large f).2.2 t (fun _ _ _ _ _ _=>by dsimp only [t];split <;> norm_num)
  have norm := PhysicalRootedLaw.mean P R mp (NativeLateMainJointLaw.lift X)
  have h : J.prob F=markedMean (originalSampler k N large) (M N) f X/mass := by
    change J.mean (NativeLateMainJointLaw.lift X)=_
    rw [norm,NativeLateMainJointLaw.original (k:=k) large env f X]
  have keep := (Jdata.2.2 mp).1
  have cap : J.prob F≤48*exp (-(969/1000:ℝ)*H N) := by
    rw [h]
    apply (div_le_iff₀ mp).mpr
    have num := sum.trans (mul_le_mul_of_nonneg_left b (by norm_num))
    have den := mul_le_mul_of_nonneg_right Jdata.1
      (mul_nonneg (by norm_num : (0:ℝ)≤48) (exp_pos (-(969/1000:ℝ)*H N)).le)
    have neg : -(969/1000*H N)=-(969/1000:ℝ)*H N := by ring
    rw [neg] at num
    change (1:ℝ)/8*(48*exp (-(969/1000:ℝ)*H N))≤mass*(48*exp (-(969/1000:ℝ)*H N)) at den
    change markedMean (originalSampler k N large) (M N) f X≤_ at num
    exact num.trans (by linarith only [den,mul_comm mass (48*exp (-(969/1000:ℝ)*H N))])
  have sub := (AcceptedCountTransfer.restrict_test J A F).trans cap
  have nonneg : 0≤(conditioned J A).prob F :=
    (conditioned J A).mean_nonneg (fun _ _=>by split <;> norm_num)
  exact ⟨keep,cap,by linarith only [sub,mul_le_mul_of_nonneg_right keep nonneg]⟩
end LateInternalRealizedRare
set_option linter.hashCommand false in
#print axioms LateInternalRealizedRare.prospective
set_option linter.hashCommand false in
#print axioms LateInternalRealizedRare.normalized
