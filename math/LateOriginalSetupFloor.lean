module

public import LatePrivateFieldAcquisition
public import LateAuxiliaryTupleLaw
public import PhysicalOriginalEpochFloor

@[expose] public section

/-! Astra 6.2. Integrate the source supply and the auxiliary covering
test under their original normalized field laws, before private classes
are drawn. Early factors in auxiliary setup are usable outcomes. -/
noncomputable section
namespace LateOriginalSetupFloor
open Filter Real Finset FiniteExpectation OriginalFieldLaw
open IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (reserve fieldHeight fieldDegree)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (AuxDraw)
open LateUniformOpenedProbes (auxiliaryDraws)
open NativeLateMainJointLaw (Tape law accepted)
open PrivateWindowMinimum (represented)
open LatePrivateRepresentedSupply (descendants)
open MainPrivateGenusLimit (Rough)
open PrivateVirtualUniform (indicator)
open scoped Classical BigOperators Topology
set_option maxRecDepth 19000
set_option maxHeartbeats 5400000

private theorem supportedProbability {X : Type*} (P : Law X) (A : X→Prop) :
    (LateAuxiliaryTupleLaw.supported P).prob (fun z=>A z.val)=P.prob A :=
  LateAuxiliaryTupleLaw.supportedMean P (fun z=>if A z then 1 else 0)

theorem independent {X Y : Type*} (P : Law X) (Q : Law Y) (A : X→Prop) (B : Y→Prop)
    (pay : X→Y→ℝ) (s δ : ℝ) (s0 : 0≤s) (δ0 : 0≤δ) (loss : Q.mean (fun y=>indicator (¬B y))≤δ)
    (nn : ∀x∈P.support,∀y∈Q.support,0≤pay x y)
    (hit : ∀x∈P.support,A x → ∀y∈Q.support,B y → s≤pay x y) :
    s*(P.prob A-δ)≤P.mean (fun x=>Q.mean (pay x)) := by
  have point (x) (hx : x∈P.support) : s*(indicator (A x)-δ)≤Q.mean (pay x) := by
    by_cases a : A x
    · have each (y) (hy : y∈Q.support) : s*(1-indicator (¬B y))≤pay x y := by
        by_cases b : B y
        · simpa only [indicator,not_true_eq_false,b,if_false,sub_zero,mul_one] using hit x hx a y hy b
        · simpa only [indicator,b,not_false_eq_true,if_true,sub_self,mul_zero] using nn x hx y hy
      have total:=Q.mono each
      rw [Q.mean_scale,Q.mean_sub,Q.mean_const] at total
      simpa only [indicator,a,if_true] using
        (mul_le_mul_of_nonneg_left (sub_le_sub_left loss 1) s0).trans total
    · simp only [indicator,a,if_false,zero_sub]
      exact (mul_nonpos_of_nonneg_of_nonpos s0 (neg_nonpos.mpr δ0)).trans (Q.mean_nonneg (nn x hx))
  have total:=P.mono point
  rw [P.mean_scale,P.mean_sub,P.mean_const] at total
  exact total

theorem small : ∀ᶠ N : ℕ in atTop,3*exp (-H N)+(D N)^(-2*B N)+(exp (-H N/2)+exp (-H N))≤1/8 := by
  have h:=FifthOwnRationalPopulation.timeTop
  have t : Tendsto (fun N : ℕ=>exp (-H N)) atTop (𝓝 0) := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  have half : Tendsto (fun N : ℕ=>exp (-H N/2)) atTop (𝓝 0) := by
    have q:=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h.atTop_div_const (by norm_num : (0:ℝ)<2)))
    simpa only [neg_div, Function.comp_def] using q
  have e : Tendsto (fun N : ℕ=>2*exp (-H N)+exp (-H N/2)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (t.const_mul 2).add half
  filter_upwards [PhysicalOriginalEpochFloor.small,e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16))] with N orig tail
  linarith only [orig,tail]

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(positive : 0<N),∀[NeZero N],Odd N → Rough N →
    ∀n m : ℕ,n+2=mainDegree N → m+2=fieldDegree k N →
    ∀(S : Seed N n (M N)) (T : Seed N m (fieldHeight k N)) (large : 64≤N.size)
      (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N)),
    let P:=law k N (M N) (n+2) large env
    let Q:=LateAuxiliaryTupleLaw.actual (m:=m) jp pool N.size
    let mainGood:=fun z : Tape=>accepted (N:=N) S.base.form z ∧
      ¬MainPhysicalPrivateQuota.misses positive (KalaiOuterAcceptance.scale_covers N)
        (represented (LatePrivateSourceCoverage.mask true large S.base.form (descendants (k:=k) large S.base.form) z)) (reserve k/32)
    let auxGood:=fun xs : Fin N.size→AuxDraw k N m jp pool=>
      LateAuxiliaryCoveringSetup.usable (j:=k) T.base.form jp (auxiliaryDraws xs)
    ∀(pay : ↥P.support→(Fin N.size→AuxDraw k N m jp pool)→ℝ) (s : ℝ),0≤s →
      (∀z xs,0≤pay z xs) → (∀z,mainGood z.val → ∀xs,auxGood xs → s≤pay z xs) →
      s*(7/8)≤(LateAuxiliaryTupleLaw.supported P).mean (fun z=>Q.mean (pay z)) := by
  have lt':12≤k:=by omega
  filter_upwards [LatePrivateFieldAcquisition.original late rh grh,LateAuxiliaryTupleLaw.covering rh grh lt',small]
    with N acquisition auxiliary cost
  intro pos nz odd rough n m dn dm S T large jp env pool P Q mainGood auxGood pay s s0 nn hit
  let Dm:=3*exp (-H N)+(D N)^(-2*B N)
  let Da:=exp (-H N/2)+exp (-H N)
  have goodP : 1-Dm≤P.prob mainGood:=acquisition pos odd rough n dn S.irreducible S.monic S.degree S.base large env
  have goodQ : Q.mean (fun v=>indicator (¬auxGood v))≤Da:=auxiliary m dm pos odd rough T large jp pool
  let J:=LateAuxiliaryTupleLaw.supported P
  have mainEq : J.prob (fun z=>mainGood z.val)=P.prob mainGood:=supportedProbability P mainGood
  have val:=independent J Q (fun z=>mainGood z.val) auxGood pay s Da s0 (by positivity) goodQ
    (fun z _ v _=>nn z v) (fun z _ h v _ g=>hit z h v g)
  rw [mainEq] at val
  have low : 7/8≤P.prob mainGood-Da := by dsimp only [Dm] at goodP;dsimp only [Da];linarith only [cost,goodP]
  exact (mul_le_mul_of_nonneg_left low s0).trans val
end LateOriginalSetupFloor
set_option linter.hashCommand false in
#print axioms LateOriginalSetupFloor.actual
