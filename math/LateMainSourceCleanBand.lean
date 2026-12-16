module

public import LateMainSourceFirstStep
public import LateMainSourceCleanPoint

@[expose] public section

/-! Astra 6.2. Average the actual failed source tags on the same field
and the same coefficient word, for all five late-main windows. -/
noncomputable section
namespace LateMainSourceCleanBand
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Bands Tagged)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule (childCeiling actualGuards)
open NativeLateMainRootTape (originalSampler originalSamplerTape)
open NativeLateMainOwnMean (coefficients)
open NativeLateMainOwnRare (rare deficient)
open NativeLateMainFixedCount (centre)
open NativeLateMainJointLaw (Tape law accepted)
open FifthIncomingPublic (BaseFamily markedMean)
open MainPrivateGenusLimit (Rough)
open LateMainSourceFirstStep (Child)
open LateMainSourceCleanPoint (Bad ownBad fails charge charge_pos)
open LateMainSourceIncidence (lostPoints rawLoss originalLoss)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000

def fraction {k N n : ℕ} [NeZero N] (retained : Bool) (i : Fin 5) (s : ℕ)
    (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Bad (fun q : Child k N i=>q.val)) (z : Tape) : ℝ :=
  let P:=sourcePrimes (lowEdge s)
  (((P.filter (fun p=>fails (fun q : Child k N i=>q.val) bad retained k i p
    z.1.1 z.1.2 large (f z.1.1 z.1.2) z.2)).card:ℝ)/(P.card:ℝ))

theorem bandPoint {k N n : ℕ} [NeZero N] (retained : Bool) (i : Fin 5) (s : ℕ)
    (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Bad (fun q : Child k N i=>q.val)) (z : Tape)
    (cp : ∀p∈sourcePrimes (lowEdge s),0<centre k N i p)
    (floor : ∀p∈sourcePrimes (lowEdge s),IsUnit (z.1.1:ZMod N) →
      ¬deficient k N i p z.1.1 z.1.2 →
      (AuxiliaryPrintedNativeMoments.lowerConstant/8)*centre k N i p≤
      LateMainSourceCleanPoint.localMean (N:=N) retained k i p z.1.1 z.1.2 large (f z.1.1 z.1.2)) :
    fraction retained i s large f bad z≤
      (1/((sourcePrimes (lowEdge s)).card:ℝ))*
        (∑p∈sourcePrimes (lowEdge s),if ownBad (N:=N) retained k i p
          z.1.1 z.1.2 large (f z.1.1 z.1.2) z.2 then 1 else 0)+
      charge*rawLoss (fun q : Child k N i=>q.val) bad k N n i (lowEdge s) z.1.1 z.1.2
        (f z.1.1 z.1.2) z.2 := by
  let U:=sourcePrimes (lowEdge s)
  let a:ℝ:=1/(U.card:ℝ)
  let W:=fun p=>if ownBad (N:=N) retained k i p z.1.1 z.1.2 large (f z.1.1 z.1.2) z.2 then (1:ℝ) else 0
  let L:=fun p=>lostPoints (fun q : Child k N i=>q.val) bad k N n i p z.1.1 z.1.2
    (f z.1.1 z.1.2) z.2
  let C:=fun p=>if IsUnit (z.1.1:ZMod N) then (L p).card else 0
  let B:=fun p=>fails (fun q : Child k N i=>q.val) bad retained k i p z.1.1 z.1.2 large (f z.1.1 z.1.2) z.2
  have a0 : 0≤a := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have paid (p : ℕ) (hp : p∈U) :
      (if B p then (1:ℝ) else 0)≤W p+charge*((C p:ℝ)/centre k N i p) :=
    by
      have x:=LateMainSourceCleanPoint.perTag (fun q : Child k N i=>q.val) bad retained i p z.1.1 z.1.2 large
        (f z.1.1 z.1.2) z.2 (cp p hp) (floor p hp)
      by_cases unit : IsUnit (z.1.1:ZMod N) <;> simpa only [B,W,C,L,unit,if_true,if_false,Nat.cast_zero] using x
  have LHS : fraction retained i s large f bad z=a*∑p∈U,if B p then (1:ℝ) else 0 := by
    change ((U.filter B).card:ℝ)/(U.card:ℝ)=_
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    dsimp only [a]
    ring
  have comb :
      rawLoss (fun q : Child k N i=>q.val) bad k N n i (lowEdge s) z.1.1 z.1.2
        (f z.1.1 z.1.2) z.2=a*(∑p∈U,(C p:ℝ)/centre k N i p) := by
    by_cases unit : IsUnit (z.1.1:ZMod N)
    · simp only [rawLoss,if_pos unit,C,L]
      rw [mul_sum]
      exact sum_congr rfl (fun p _=>by simp only [a,U,L,div_eq_mul_inv,mul_inv_rev];ring)
    · simp only [rawLoss,if_neg unit,C,Nat.cast_zero,zero_div,sum_const_zero,mul_zero]
  rw [LHS,comb]
  change _≤a*(∑p∈U,W p)+charge*(a*(∑p∈U,(C p:ℝ)/centre k N i p))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum paid) a0).trans_eq
  rw [sum_add_distrib,←mul_sum,mul_add]
  ring

theorem originalIdentity {k N n : ℕ} (i : Fin 5) (s : ℕ) (large : 64≤N.size) (env : 0<envSize (M N))
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Bad (fun q : Child k N i=>q.val)) :
    (law k N (M N) (n+2) large env).mean (fun z : Tape =>
      rawLoss (fun q : Child k N i=>q.val) bad k N n i (lowEdge s) z.1.1 z.1.2 (f z.1.1 z.1.2) z.2)=
      originalLoss (originalSampler k N large) (fun q : Child k N i=>q.val) bad k N n i (lowEdge s) f := by
  let T:=fun Q r xs=>rawLoss (fun q : Child k N i=>q.val) bad k N n i (lowEdge s) Q r (f Q r) xs
  change (joint (PhysicalUnmarkedLaw.rational (M N) env) (fun _=>coefficients k N n large)).mean
    (fun z : Tape=>T z.1.1 z.1.2 z.2)=_
  rw [PhysicalUnmarkedLaw.integrate]
  unfold originalLoss
  apply congrArg (originalMean (M N))
  funext Q r
  rw [originalSamplerTape]
  exact OriginalFiniteCoefficientLaw.original _ _ _ _ _ _

private theorem probOr {Ω : Type*} (P : Law Ω) (A B : Ω→Prop) :
    P.prob (fun x=>A x ∨ B x)≤P.prob A+P.prob B := by
  rw [Law.prob,Law.prob,Law.prob,←P.mean_add]
  apply P.mono
  intro x _
  by_cases a : A x <;> by_cases b : B x <;> simp [a,b]

private theorem average {k N n : ℕ} [NeZero N] (retained : Bool) (i : Fin 5) (s : ℕ)
    (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Bad (fun q : Child k N i=>q.val)) (J : Law Tape) (own debt : ℝ)
    (nonempty : (sourcePrimes (lowEdge s)).Nonempty)
    (cp : ∀p∈sourcePrimes (lowEdge s),0<centre k N i p)
    (floor : ∀z∈J.support,∀p∈sourcePrimes (lowEdge s),IsUnit (z.1.1:ZMod N) →
      ¬deficient k N i p z.1.1 z.1.2 →
      (AuxiliaryPrintedNativeMoments.lowerConstant/8)*centre k N i p≤
      LateMainSourceCleanPoint.localMean (N:=N) retained k i p z.1.1 z.1.2 large (f z.1.1 z.1.2))
    (price : ∀p∈sourcePrimes (lowEdge s),J.prob (fun z=>ownBad (N:=N) retained k i p z.1.1 z.1.2 large
      (f z.1.1 z.1.2) z.2)≤own)
    (loss : J.mean (fun z=>rawLoss (fun q : Child k N i=>q.val) bad k N n i (lowEdge s)
      z.1.1 z.1.2 (f z.1.1 z.1.2) z.2)≤debt) :
    J.mean (fraction retained i s large f bad)≤own+charge*debt := by
  let U:=sourcePrimes (lowEdge s)
  let a:ℝ:=1/(U.card:ℝ)
  let W:=fun p (z : Tape) => if ownBad (N:=N) retained k i p z.1.1 z.1.2 large
    (f z.1.1 z.1.2) z.2 then (1:ℝ) else 0
  let L:=fun z : Tape=>rawLoss (fun q : Child k N i=>q.val) bad k N n i (lowEdge s)
    z.1.1 z.1.2 (f z.1.1 z.1.2) z.2
  have ap : 0<a := div_pos zero_lt_one (Nat.cast_pos.mpr (card_pos.mpr nonempty))
  have h : J.mean (fraction retained i s large f bad)≤J.mean (fun z=>a*(∑p∈U,W p z)+charge*L z) :=
    J.mono (fun z hz=>bandPoint retained i s large f bad z cp (floor z hz))
  rw [J.mean_add,J.mean_scale,J.mean_scale,J.mean_sum] at h
  have top : a*(∑p∈U,J.mean (W p))≤own := by
    have b := mul_le_mul_of_nonneg_left (sum_le_sum (s:=U) (fun p hp=>price p hp)) ap.le
    change a*(∑p∈U,J.mean (W p))≤a*(∑_p∈U,own) at b
    refine b.trans_eq ?_
    simp only [sum_const,nsmul_eq_mul,a]
    field_simp [(Nat.cast_pos.mpr (card_pos.mpr nonempty) : 0<(U.card:ℝ)).ne']
  exact h.trans (add_le_add top (mul_le_mul_of_nonneg_left loss charge_pos.le))

def ownCharge : ℝ := 1+NativeLateMainOwnRealizedTail.charge

def debitBudget (k N : ℕ) (i : Fin 5) (m : Child k N i→ℝ) : ℝ :=
  let η:=LateMainSourceSelection.charge*(D N)^(-7*B N)
  (D N)^(130:ℝ)*(3*(∑q : Child k N i,m q/(q.val:ℝ))+
    6*sqrt η*(1+log (childCeiling k N i:ℝ)))

theorem both {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(i : Fin 5) (s : ℕ),Bands N i s →
    ∀(n : ℕ),n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)),
    let f:=base.form
    let P:=law k N (M N) (n+2) large env
    let A:=accepted (N:=N) f
    let K:=conditioned P A
    ∀bad : Bad (fun q : Child k N i=>q.val),
      let m:=fun q : Child k N i=>markedMean (originalSampler k N large) (M N) f (q:=q.val)
        (fun Q r t xs=>if bad q Q r t xs then 1 else 0)
      let error:=ownCharge*(D N)^(-7*B N)+charge*debitBudget k N i m
      P.mean (fraction false i s large f bad)≤error ∧ K.mean (fraction true i s large f bad)≤2*error := by
  filter_upwards [LateMainSourceFirstStep.actual late rh grh,LateMainSourceMeanFloor.actual late rh grh,
    NativeLateMainOwnRealizedTail.original late rh grh,NativeLateMainOwnRare.original late rh 1 zero_lt_one,
    LateAuxiliaryRates.expPrice 1 0 1 (by norm_num) (by norm_num) zero_lt_one,
    MainRoutedTopNormalization.bandTags] with N first floor tail rareLaw price tags
  intro nz odd rough i s band n deg G irr mon bd base large env f P A K bad m error
  obtain ⟨nonempty,tag⟩:=tags i s band
  let U:=sourcePrimes (lowEdge s)
  let L:=fun z : Tape=>rawLoss (fun q : Child k N i=>q.val) bad k N n i (lowEdge s)
    z.1.1 z.1.2 (f z.1.1 z.1.2) z.2
  let η:=(D N)^(-7*B N)
  let d:=debitBudget k N i m
  have mFloor := fun (p : ℕ) (hp : p∈U) => floor odd rough i p n (tag p hp).1 deg irr mon bd base large
  have loss : P.mean L≤d := (originalIdentity i s large env f bad).le.trans
    (first odd rough i s band n deg irr mon bd base large env bad)
  have support (z : Tape) (hz : z∈P.support) :
      z.1.1∈fieldPrimes (M N) ∧ z.1.2∈offsets (M N) := mem_product.mp (mem_sigma.mp hz).1
  have lose0 (z : Tape) (_hz : z∈P.support) : 0≤L z := by
    change 0≤rawLoss _ _ _ _ _ _ _ _ _ _ _
    unfold rawLoss
    split
    · apply sum_nonneg
      intro p hp
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mFloor p hp).1.le)
    · exact le_rfl
  have ⟨p0,hp0⟩:=nonempty
  have ap : 1/2≤P.prob A := (rareLaw odd rough i p0 (tag p0 hp0).1 n deg base large env).1
  have allowed : exp (-(1*H N))≤η :=
    by simpa only [one_mul,neg_one_mul,rpow_zero,mul_one] using price
  have ow (p : ℕ) (hp : p∈U) :
      P.prob (fun z=>ownBad (N:=N) false k i p z.1.1 z.1.2 large (f z.1.1 z.1.2) z.2)≤ownCharge*η ∧
      K.prob (fun z=>ownBad (N:=N) true k i p z.1.1 z.1.2 large (f z.1.1 z.1.2) z.2)≤2*ownCharge*η := by
    have t:=tail odd rough i p n (tag p hp).1 deg irr mon bd base large env
    have r:=rareLaw odd rough i p (tag p hp).1 n deg base large env
    have q:=mul_le_mul_of_nonneg_left allowed (by norm_num : (0:ℝ)≤2)
    refine ⟨(probOr P _ _).trans ?_,(probOr K _ _).trans ?_⟩
    · unfold ownCharge
      linarith only [r.2.1,allowed,t.1]
    · have t0 : 0≤K.prob (fun z=>NativeLateMainOwnRealizedTail.failure (N:=N) true k i p z.1.1 z.1.2 large
          (f z.1.1 z.1.2) z.2) :=
        K.mean_nonneg (fun z _=>by split <;> norm_num)
      unfold ownCharge
      linarith only [r.2.2,q,t.2,t0]
  have accLoss : K.mean L≤2*d := by
    have g : P.prob A*K.mean L≤P.mean L := by
      rw [conditionalIntegral]
      apply P.mono
      intro z hz
      by_cases yes : A z
      · simp [keep,yes]
      · simp only [keep,if_neg yes]
        exact lose0 z hz
    have s0 : 0≤K.mean L := K.mean_nonneg
      (fun z hz=>lose0 z (PhysicalPrimeSetupTransfer.supported P A hz))
    linarith only [g,loss,mul_le_mul_of_nonneg_right ap s0]
  have orig := average false i s large f bad P (ownCharge*η) d nonempty
    (fun p hp=>(mFloor p hp).1) (fun z hz p hp unit enough=>
      ((mFloor p hp).2 z.1.1 (support z hz).1 z.1.2 (support z hz).2 unit enough).1)
    (fun p hp=>(ow p hp).1) loss
  have keep := average true i s large f bad K (2*ownCharge*η) (2*d) nonempty
    (fun p hp=>(mFloor p hp).1) (fun z hz p hp unit enough=>by
      have s := support z (PhysicalPrimeSetupTransfer.supported P A hz)
      exact ((mFloor p hp).2 z.1.1 s.1 z.1.2 s.2 unit enough).2.1)
    (fun p hp=>(ow p hp).2) accLoss
  exact ⟨orig,keep.trans_eq (by dsimp only [error,η,d];ring)⟩

end LateMainSourceCleanBand
set_option linter.hashCommand false in
#print axioms LateMainSourceCleanBand.both
