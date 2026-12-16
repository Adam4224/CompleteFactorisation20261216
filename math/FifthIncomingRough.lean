module

public import FifthIncomingClosed
public import FifthChildWideCount

@[expose] public section

/-! Astra 6.2. Incoming source-to-child loss on every rough input at the fixed schedule. -/
noncomputable section
namespace FifthIncomingRough
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization FifthIncomingPooledBudget FifthIncomingPublic
open FifthSourcePairCase FifthOwnSeparated
open scoped Classical Topology BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

/-- Forget the root congruence and the coprimality filter at q, retaining
the original tagged point. Both points of a pair may use different tags. -/
theorem tagProjection {q y M V P Q r : ℕ} (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) :
    ∃p∈sourcePrimes P,v∈ownPoints y M V p Q r := by
  obtain ⟨box,num,strip,_⟩ := mem_filter.mp hv
  obtain ⟨p,hp,tag⟩ := mem_biUnion.mp num
  obtain ⟨k,elig,eq⟩ := mem_image.mp tag
  obtain ⟨range,sm,_⟩ := mem_filter.mp elig
  exact ⟨p,hp,mem_filter.mpr ⟨box,mem_image.mpr ⟨k,mem_filter.mpr
    ⟨range,sm,Nat.coprime_one_right k⟩,eq⟩,strip,Subsingleton.elim _ _⟩⟩

theorem pointUnit (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀(q P n Q r : ℕ) (F : Polynomial (ZMod 2)) (base : BaseFamily N n (M N) F),
    PrintedOctave N P → (∀ l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    F.Monic → Irreducible F → F.natDegree=n+2 → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀(s : ZMod q) (v : ℕ×ℕ), v∈sourcePoints q (y N) (M N) (V N) P Q r s →
      IsCoprime (FieldIncidences.evaluation (base.form Q r) v) (FifthSourceUnit.step Q r v) := by
  filter_upwards [FifthOwnSource.shape rh,coefficientPrices] with N shapes prices
  intro q P n Q r F base print rough mon irr fd hQ hr s v hv
  with_reducible
    obtain ⟨p,hp,own⟩ := @tagProjection q (y N) (M N) (V N) P Q r s v hv
  have ⟨_,_,pS,yS,_⟩ := shapes p (printedTag print hp)
  have high := (samplingPrimeAbove N Q prices.1 prices.2.1 hQ).2
  obtain ⟨_,_,_,anchor,binary⟩ := base.valid Q hQ r hr
  change baseForm 2 (base.form Q r)=F at binary
  change FieldIncidences.evaluation (base.form Q r) (r,Q)=N at anchor
  with_reducible
    exact @ownBaseUnit n (y N) (M N) (V N) P p Q r N (roughCutoff N) (base.form Q r) hp hQ hr
      pS yS high rough anchor (binary.symm ▸ irr) (binary.symm ▸ mon) (binary.symm ▸ fd) v own

theorem energy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (P n : ℕ),PrintedOctave N P → n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀q : FifthChildRationalPopulation.Octave N,
    ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀ (base : FifthIncomingPublic.BaseFamily N n (M N) F)
      (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
    (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
        exact sourceCoefficientEnergy (FifthIncomingPublic.originalSampler N large sp)
          q.val (y N) (childY N) (M N) (V N) P base.form
          (fun Q r s => FifthIncomingPublic.sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) (keep Q r s))≤
            (66+624*(N.size:ℝ)^30760)*((D N)^(194:ℝ)/(q.val:ℝ))^2) := by
  obtain ⟨C,C0,weighted⟩ := FifthIncomingPublic.fifthWeightedCountOfUnits rh grh
  filter_upwards [weighted,actualAllowance rh C0,residualBudget rh,diagonalBudgets rh,poolLog rh,
    normalizePrinted rh,pointUnit rh,fieldAndWidthTop.1.eventually_ge_atTop 32,primeMargins,FifthChildRationalPopulation.arithmetic]
    with N weighted allow residual diagonal pop norm units m32 price ar
  intro P n band deg rough q F monic irr fd base large sp keep
  letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
  have mp : (1:ℝ)<M N := by exact_mod_cast (show 1<M N by change 1<fieldHeight N;omega)
  have env : 0<envSize (M N) :=
    (div_pos (sq_pos_of_pos (zero_lt_one.trans mp)) (mul_pos (by norm_num) (log_pos mp))).trans_le
      (envLower rh m32 price.2.1)
  obtain ⟨h,yp,vp,pM,qv,a0,c0,_,priced,wcap⟩ := norm P band q
  have q2 := ((by decide : 2<32).trans_le (ar q).widthLarge).trans (ar q).widthGuard
  obtain ⟨diag,finite⟩ := diagonal P band q
  let w := fun Q r s => FifthIncomingPublic.sourceWeight q.val (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)
  have wBound (Q : ℕ) (_ : Q∈fieldPrimes (M N)) (r : ℕ) (_ : r∈offsets (M N))
      (s : ZMod q.val) (v : ℕ×ℕ) (hv : v∈sourcePoints q.val (y N) (M N) (V N) P Q r s)
      (xs : List (Option ℤ)) : 0≤w Q r s v xs ∧ w Q r s v xs≤capWeight N P h := by
    with_reducible exact wcap Q r s v xs (keep Q r s) hv
  have eqM : ShortScorePhysicalWidth.fieldM N=M N := rfl
  rw [eqM] at weighted
  have unitq (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) (s : ZMod q.val)
      (v : ℕ×ℕ) (hv : v∈sourcePoints q.val (y N) (M N) (V N) P Q r s) :
      IsCoprime (FieldIncidences.evaluation (base.form Q r) v) (FifthSourceUnit.step Q r v) := by
    with_reducible exact units q.val P n Q r F base band rough monic irr fd hQ hr s v hv
  exact weighted n q.val (y N) P deg ((by decide : 4≤32).trans m32) env yp vp pM
      q2 qv (allow P band q) (pop P band q).1 (residual P band q) diag finite F monic irr fd base
      unitq
      (capWeight N P h) ((D N)^(194:ℝ)) a0 c0.le priced w wBound large sp

open FifthIncomingDebit
def childOutside (N n q : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (a : Fin (n+2)→ℤ) : Prop :=
  let P := childBox q (y N) (M N) (childV N) Q r s
  let Z := FifthChildFieldCount.count N n q Q r (f Q r) P
  let μ := FifthChildRootLaw.conditionalMean N n Q r q (f Q r) s Z
  Z a<μ/2 ∨ 3*μ/2<Z a

def bad (C : ℝ) (N n q : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :=
  failure (rationalBad C N q) (childOutside N n q f)

theorem markedOutside (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
      ∀q : FifthChildRationalPopulation.Octave N,∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
          exact markedMean (originalSampler N large sp) (M N) base.form
            (fun Q r s xs => if bad C N n q.val base.form Q r s xs then 1 else 0)≤FifthIncomingClosed.price N) := by
  obtain ⟨C,C0,marked⟩ := actualFirstChildMass rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [marked,FifthChildAnyModulus.fixedLevelTwoSided rh grh 1 (by norm_num),FifthChildRationalPopulation.referenceFromRH rh,
    FifthChildSchedule.liveRange,FifthChildRationalPopulation.arithmetic,FifthOwnSource.prices]
    with N pay conditional reference ranges ar ownPrices
  intro n degree rough q F monic irr fd base large sp
  letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
  have h (p : ℕ) (pp : p.Prime) (hp : p≤y N) : ¬p∣N := rough p pp (hp.trans ownPrices.2.1)
  unfold FifthIncomingClosed.price bad
  apply pay n degree q large sp base.form (childOutside N n q.val base.form) _ (exp_pos _).le
  intro Q hQ r hr s hs population close
  obtain ⟨anchor,digits,bits,original,binary⟩ := base.valid Q hQ r hr
  have anchor' : FifthBaseCenter.homogeneous (base.c Q r) (mainDegree N) (r:ℤ) (Q:ℤ)=N := by
    rw [←degree]
    exact anchor
  have digits' (j : ℕ) (jp : 0<j) (jd : j≤mainDegree N) : |(base.c Q r j:ℝ)|≤(Q:ℝ)/2 :=
    digits j jp (degree.symm ▸ jd)
  have bcase : baseForm 2 (base.form Q r)=F := binary
  have i : Irreducible (baseForm 2 (base.form Q r)) := bcase.symm ▸ irr
  have m : (baseForm 2 (base.form Q r)).Monic := bcase.symm ▸ monic
  have d : (baseForm 2 (base.form Q r)).natDegree=n+2 := bcase.symm ▸ fd
  have bound := conditional q.val n Q r (base.c Q r) (base.e Q r) degree
    (((by decide : 2<32).trans_le (ar q).widthLarge).trans (ar q).widthGuard)
    (FifthChildRationalPopulation.octData q).2.2 ranges.2.2.2.2 hQ hr h anchor' digits' bits
    original i m d s hs (reference q).1 population close
  have cert := bound.2.2.2.2
  have field : ShortScorePhysicalWidth.fieldM N=M N := rfl
  rw [field] at cert
  unfold childOutside
  simp only [BaseFamily.form,FifthChildRationalPopulation.Cutoff,y] at cert ⊢
  convert cert using 1
  apply congrArg (FifthChildRootLaw.conditionalMean N n Q r q.val (fixed n Q r (base.c Q r) (base.e Q r)) s)
  funext a
  split <;> rename_i h <;> simp only [h,if_true,if_false]

def weightedLoss (C : ℝ) (N n q P : ℕ) [Fact q.Prime]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (keep : ℕ→ℕ→ZMod q→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop) :=
  let w := fun Q r s => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)
  markedMean (originalSampler N large sp) (M N) f (fun Q r s xs => if bad C N n q f Q r s xs then
    sourceLoad (y N) (childY N) (M N) (V N) P f w Q r s xs else 0)


open FifthIncomingClosed (rateFactor price)
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (P n : ℕ),PrintedOctave N P → n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ∀q : FifthChildRationalPopulation.Octave N,ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      (∑q : FifthChildRationalPopulation.Octave N,
        by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
           exact weightedLoss C N n q.val P base.form large sp (keep q))≤exp (-(28*ShortDescent.rate N)) := by
  obtain ⟨C,C0,mark⟩ := markedOutside rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [mark,energy rh grh,geometry,FifthIncomingClosed.exponentialRate] with N mark en geo decay
  intro P n band degree rough F monic irr fd base large sp keep
  have d := zero_lt_one.trans_le geo.1
  have price0 : 0≤rateFactor N := mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg d.le _)) (sqrt_nonneg _)
  let I := FifthChildRationalPopulation.Octave N
  let loss (q : I) : ℝ := by
    letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
    exact weightedLoss C N n q.val P base.form large sp (keep q)
  have one (q : I) : loss q≤rateFactor N*(1/(q.val:ℝ)) := by
    letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
    have bound := debitAtRoot large sp base.form (keep q) (bad C N n q.val base.form) (price N)
      (mark n degree rough q F monic irr fd base large sp)
      (en P n band degree rough q F monic irr fd base large sp (keep q))
    have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (Fact.out : q.val.Prime).pos
    rw [abs_of_nonneg (div_nonneg (rpow_nonneg d.le _) q0.le)] at bound
    exact bound.trans_eq (by unfold rateFactor;ring)
  have sum := sum_le_sum (s:=(univ : Finset I)) (fun q _ => one q)
  rw [←mul_sum] at sum
  apply le_trans _ decay
  exact sum.trans ((mul_le_mul_of_nonneg_left (octaveMass (childY N) (Nat.pow_pos (by decide))) price0).trans_eq (mul_comm _ _))


end FifthIncomingRough
#print axioms FifthIncomingRough.pointUnit
#print axioms FifthIncomingRough.energy
#print axioms FifthIncomingRough.original
