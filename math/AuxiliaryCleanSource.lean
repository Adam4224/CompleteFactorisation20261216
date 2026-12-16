module

public import AuxiliaryCleanTape

@[expose] public section

/-! Astra 6.2. The true-mean and descendant tests for one literal
auxiliary source slot, charged before any adaptive selection. -/
noncomputable section
namespace AuxiliaryCleanSource
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryChildDebit (childMass)
open AuxiliaryCleanTape
open AuxiliarySameFieldIncoming (S)
open AuxiliarySearchCalibration (meanFloorConstant)
open AuxiliaryNativeWeights (own)
open AuxiliaryIncomingReferenceBudget (sourceCoefficient)
open AuxiliaryPrintedNativeMoments (hits)
open AuxiliaryOriginalMoment (count avg)
open AuxiliaryFiniteTransfer (finite)
open MainParentChildIncidences (tapeForm)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 15500

def Z {n : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) :=
  hits (q:=1) R N p f (.ordinary (e:=exponent R N)) Q r 0

def μ {n : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) :=
  finite (Q:=Q) (r:=r) N (f Q r) (0:ZMod 1) (Z R N p f Q r)

def deficiency (R : Row) (N p Q r : ℕ) : Prop :=
  count 1 p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q (r,0)<
    AuxiliaryTwentyReferences.ref R N 1 p/2

def direct {n : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (xs : List (Option ℤ)) : Prop :=
  deficiency R N p Q r ∨ μ R N p f Q r/2 < |DyadicSearchLaw.completed (Z R N p f Q r) xs-μ R N p f Q r|

def clean {n : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (Q r : ℕ) (xs : List (Option ℤ)) :=
  DescendantRecurrence.clean (tapeForm Q r (f Q r) xs) (S R N p Q r) (2^exponent R N)
    1 0 (children R N) (badNat bad Q r xs)

def failed {n : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (Q r : ℕ) (xs : List (Option ℤ)) : Prop :=
  direct R N p f Q r xs ∨ (clean R N p f bad Q r xs).card<μ R N p f Q r/4

def charge : ℝ := 4/meanFloorConstant

theorem charge_pos : 0<charge := div_pos (by norm_num) AuxiliarySearchCalibration.meanFloorConstant_pos

def inherited {n : ℕ} (R : Row) (N p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (Q r : ℕ) (xs : List (Option ℤ)) :=
    ∑q : Child R N,∑s : ZMod q.val,
      if FifthIncomingPublic.marked Q r (f Q r) s xs then
        if bad q Q r s xs then AuxiliarySameFieldIncoming.sourceCount R N p f (fun _ _ _ _ _=>True) Q r s xs else 0
      else 0

theorem atField {R : Row} {N n p Q r : ℕ}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Status R N) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (Qq : ∀q : Child R N,Q.Coprime q.val) (Nq : ∀q : Child R N,¬q.val∣N)
    (anchor : FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ))
    (τp : 0<own R N 1 p)
    (μlow : ¬deficiency R N p Q r → meanFloorConstant*own R N 1 p≤μ R N p f Q r) :
    (if failed R N p f bad Q r xs then (1:ℝ) else 0)≤
    (if direct R N p f Q r xs then (1:ℝ) else 0)+charge*inherited R N p f bad Q r xs := by
  let F := tapeForm Q r (f Q r) xs
  let U := S R N p Q r
  let X := fun q t=>(FieldIncidences.X F U (2^exponent R N) 1 0 q t:ℝ)
  let c := meanFloorConstant
  let τ := own R N 1 p
  let g := μ R N p f Q r
  have cpos : 0<c := AuxiliarySearchCalibration.meanFloorConstant_pos
  have ct0 : 0≤sourceCoefficient R N p := one_div_nonneg.mpr τp.le
  have in0 : 0≤ inherited R N p f bad Q r xs := by
    unfold inherited
    apply sum_nonneg
    intro q _
    apply sum_nonneg
    intro s _
    split <;> try exact le_rfl
    split <;> try exact le_rfl
    exact mul_nonneg ct0 (Nat.cast_nonneg _)
  let D := ∑q∈children R N,∑t∈range q,if badNat bad Q r xs q t then X q t else 0
  by_cases dir : direct R N p f Q r xs
  · simp only [failed,dir,true_or,if_true,le_add_iff_nonneg_right]
    exact mul_nonneg charge_pos.le in0
  · have rational : ¬deficiency R N p Q r := fun h=>dir (Or.inl h)
    have u := μlow rational
    have gp : 0<g := (mul_pos cpos τp).trans_le u
    have close : |DyadicSearchLaw.completed (Z R N p f Q r) xs-g|≤g/2 :=
      le_of_not_gt (fun h=>dir (Or.inr h))
    have full : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
      by_contra! err
      dsimp only [DyadicSearchLaw.completed] at close
      rw [if_neg err,zero_sub,abs_neg,abs_of_pos gp] at close
      linarith only [gp,close]
    have enough : g/2≤((FieldIncidences.candidates F U (2^exponent R N) 1 0).card:ℝ) := by
      have near := (abs_le.mp close).1
      have eq : DyadicSearchLaw.completed (Z R N p f Q r) xs=(Z R N p f Q r) (PhysicalFiniteSampler.decode (n+2) xs) :=
        if_pos full
      rw [eq] at near
      change g/2≤((FieldIncidences.candidates (tapeForm Q r (f Q r) xs) (S R N p Q r) (2^exponent R N) 1 0).card:ℝ)
      dsimp only [S]
      rw [AuxiliaryActualIncidence.ownCount]
      change g/2≤(Z R N p f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
      linarith only [near]
    have exchange : sourceCoefficient R N p*D≤ inherited R N p f bad Q r xs := by
      dsimp only [D,inherited]
      rw [sumBad bad Q r xs X,mul_sum]
      apply sum_le_sum
      intro q _
      rw [mul_sum]
      apply sum_le_sum
      intro t _
      by_cases m : FifthIncomingPublic.marked Q r (f Q r) t xs
      · by_cases b : bad q Q r t xs <;>
          simp [m,b,AuxiliarySameFieldIncoming.sourceCount,Finset.filter_true,X,U,F]
      · have x0 : X q.val t.val=0 := by
          by_contra h
          have hp := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h)
          exact m (AuxiliaryActualIncidence.completeChild (f Q r) U (2^exponent R N) 0 t xs len full
            (Qq q) (Nq q) anchor (Nat.cast_pos.mp hp))
        simp only [if_neg m,x0,ite_self,mul_zero,le_refl]
    simp only [failed,dir,false_or,if_false,zero_add]
    split
    next short =>
      have loss := DescendantRecurrence.lost F U (2^exponent R N) 1 0 (children R N) (badNat bad Q r xs)
      change _≤(clean R N p f bad Q r xs).card+D at loss
      have debt : c*τ/4≤D := by linarith only [u,enough,short,loss]
      have eq : charge*(sourceCoefficient R N p*(c*τ/4))=1 := by
        dsimp only [charge,sourceCoefficient,c,τ]
        field_simp [AuxiliarySearchCalibration.meanFloorConstant_pos.ne',τp.ne']
      rw [←eq]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left debt ct0).trans exchange) charge_pos.le
    next => exact mul_nonneg charge_pos.le in0

theorem directOriginal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=degree d N → 0<p → N.Coprime p → requests R N 1 p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size),
    let u := AuxiliaryActualRootLaw.sampler N large
    let M := height d N
    tapeMean u M (n+2) (fun Q r xs=>if direct R N p base.form Q r xs then 1 else 0)≤
      (16+AuxiliaryObservedHalfTail.constant 1)*(D N)^(-6*B N) := by
  filter_upwards [AuxiliaryObservedTape.own rh grh row 1 zero_lt_one,AuxiliaryActualRationalLaw.actual rh grh row,
    OriginalWeightedExcess.exponentialReserve 8 0 (71/100) (by norm_num) le_rfl (by norm_num),
    IntegerInputScales.geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1] with N tail rat exp geo B1
  intro n p deg pp tag req rough B₂ mon irr bd base large u M
  let C := AuxiliaryObservedHalfTail.constant 1
  let δ := (D N)^(-6*B N)
  let I := fun Q r=>if deficiency R N p Q r then (1:ℝ) else 0
  let J := fun Q r xs=>if μ R N p base.form Q r/2 <
    |DyadicSearchLaw.completed (Z R N p base.form Q r) xs-μ R N p base.form Q r| then (1:ℝ) else 0
  have bound := mono u M (n+2) (f:=fun Q r xs=>if direct R N p base.form Q r xs then 1 else 0)
    (g:=fun Q r xs=>I Q r+J Q r xs) (by
      intro Q _ r _ xs _
      by_cases h₁ : deficiency R N p Q r <;>
        by_cases h₂ : μ R N p base.form Q r/2 <
          |DyadicSearchLaw.completed (Z R N p base.form Q r) xs-μ R N p base.form Q r| <;>
        norm_num [direct,I,J,h₁,h₂])
  rw [add,constantOnField,tapeEq] at bound
  have x := (rat 1 p pp (Nat.coprime_one_right p) (Or.inl rfl) req).1
  have rr : originalMean M I≤16*δ := by
    have eq : AuxiliaryOriginalMoment.avg 1 M (AuxiliaryActualRationalLaw.failures 1 p (alphabet mainD a N) M
        (alphabet d (value R.width) N))=originalMean M I := by
      rw [←avgOne I]
      congr 1
      funext Q t
      obtain ⟨r,s⟩ := t
      have eq : s=0 := Subsingleton.elim _ _
      subst s
      rfl
    rw [←eq]
    exact x.trans (mul_le_mul_of_nonneg_left ((by simpa only [add_zero,neg_mul] using exp : _≤(D N)^(-8*B N)).trans
      (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1]))) (by norm_num))
  have t := tail n p deg pp tag req rough B₂ mon irr bd base .ordinary
  exact bound.trans ((add_le_add rr t).trans_eq (by dsimp only [C,δ];ring))


theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (isSource : R.source=true) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=degree d N → 0<p → N.Coprime p → p≤parentCap R N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    (∀q : Child R N,¬q.val∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size) (bad : Status R N),
    let u := AuxiliaryActualRootLaw.sampler N large
    let M := height d N
    let f := base.form
    tapeMean u M (n+2) (fun Q r xs=>if failed R N p f bad Q r xs then 1 else 0)≤
      (16+AuxiliaryObservedHalfTail.constant 1)*(D N)^(-6*B N)+
      charge*(∑q : Child R N,AuxiliarySameFieldIncoming.constant N q.val*sqrt (childMass (M:=M) u f (bad q))) := by
  filter_upwards [directOriginal rh grh row,AuxiliarySearchCalibration.ordinaryMean rh grh row,
    AuxiliarySameFieldIncoming.source rh grh row isSource,
    AuxiliaryActualBudget.space mainD 2048 constants.2.2.1 (by norm_num),
    requestCaps row] with N directBound meanFloor incoming space caps
  intro n p deg pp tag pP rough noDiv B₂ mon irr bd base large bad u M f
  have req : requests R N 1 p := by simp only [requests,isSource,if_true];exact ⟨pP,Nat.pow_pos (by decide)⟩
  have source := meanFloor n 1 p deg pp tag (Or.inl rfl) req rough B₂ mon irr bd base
  have τp : 0<own R N 1 p := (exp_pos _).trans_le source.1
  have chargeI := mono u M (n+2)
    (f:=fun Q r xs=>if failed R N p f bad Q r xs then 1 else 0)
    (g:=fun Q r xs=> (if direct R N p f Q r xs then 1 else 0)+charge*inherited R N p f bad Q r xs) (by
      intro Q hQ r hr xs len
      have Qq (q : Child R N) : Q.Coprime q.val := by
        have qreq : requests R N q.val p := by simp only [requests,isSource,if_true];exact ⟨pP,(childBounds q).2⟩
        have pr : q.val.Prime := Fact.out
        have upper := ((caps q.val p pr.pos pp qreq).2.1.trans space.2).trans_lt (fieldPrimeData hQ).2.1
        exact (Nat.coprime_primes (fieldPrimeData hQ).1 pr).mpr upper.ne'
      have low : ¬deficiency R N p Q r → meanFloorConstant*own R N 1 p≤μ R N p f Q r := by
        intro good
        exact source.2 Q hQ r hr 0 (Or.inl rfl) (le_of_not_gt good)
      exact atField f bad xs len Qq noDiv (base.valid Q hQ r hr).2.2.2.1 τp low)
  have bound (q : Child R N) (_hq : q∈(univ : Finset (Child R N))) :
      markedMean u M f (fun Q r s xs=>if bad q Q r s xs then
        AuxiliarySameFieldIncoming.sourceCount R N p f (fun _ _ _ _ _=>True) Q r s xs else 0)≤
      AuxiliarySameFieldIncoming.constant N q.val*sqrt (childMass (M:=M) u f (bad q)) :=
    incoming n q.val p deg pp tag (childBounds q).1 (childBounds q).2 pP rough B₂ mon irr bd base large (bad q) _
  have debt : tapeMean u M (n+2) (inherited R N p f bad)≤
      ∑q : Child R N,AuxiliarySameFieldIncoming.constant N q.val*sqrt (childMass (M:=M) u f (bad q)) := by
    unfold inherited
    rw [AuxiliaryCleanTape.sum]
    exact sum_le_sum (fun q hq=>(AuxiliaryCleanTape.marked u M f _).trans_le (bound q hq))
  rw [AuxiliaryCleanTape.add,AuxiliaryCleanTape.scale] at chargeI
  exact chargeI.trans (add_le_add (directBound n p deg pp tag req rough B₂ mon irr bd base large)
    (mul_le_mul_of_nonneg_left debt charge_pos.le))

end AuxiliaryCleanSource
#print axioms AuxiliaryCleanSource.atField
#print axioms AuxiliaryCleanSource.directOriginal

#print axioms AuxiliaryCleanSource.original
