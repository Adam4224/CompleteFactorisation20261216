module

public import AuxiliaryCleanSource

@[expose] public section

/-! Astra 6.2. The true-mean and descendant tests for an original
marked internal auxiliary request. -/
noncomputable section
namespace AuxiliaryCleanInternal
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryChildDebit (childMass)
open AuxiliaryCleanTape
open AuxiliaryCleanSource (charge_pos)
open AuxiliarySameFieldIncoming (S bandCount)
open AuxiliarySearchCalibration (meanFloorConstant)
open AuxiliaryNativeWeights (own)
open AuxiliaryIncomingReferenceBudget (parentCoefficient band active bandEdges rowCuts)
open AuxiliaryPrintedNativeMoments (hits)
open AuxiliaryOriginalMoment (count avg)
open AuxiliaryFiniteTransfer (finite)
open MainParentChildIncidences (tapeForm)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7600000
set_option maxRecDepth 15700

abbrev Parent (k : ℕ) := {l : ℕ // l∈band k}

instance parentPrime {k : ℕ} (l : Parent k) : Fact l.val.Prime := ⟨(mem_filter.mp l.property).2⟩
instance parentNz {k : ℕ} (l : Parent k) : NeZero l.val := ⟨(parentPrime l).out.ne_zero⟩

def Z {n q : ℕ} (R : Row) (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :=
  hits (q:=q) R N 1 f (.ordinary (e:=exponent R N))

def μ {n q : ℕ} (R : Row) (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) :=
  finite (Q:=Q) (r:=r) N (f Q r) s (Z R N f Q r s)

def deficiency {q : ℕ} (R : Row) (N Q r : ℕ) (s : ZMod q) : Prop :=
  count q 1 (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q (r,s)<
    AuxiliaryTwentyReferences.ref R N q 1/2

def direct {n q : ℕ} (R : Row) (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : Prop :=
  deficiency R N Q r s ∨ μ R N f Q r s/2 < |Z R N f Q r s (PhysicalFiniteSampler.decode (n+2) xs)-μ R N f Q r s|

def clean {n q : ℕ} (R : Row) (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :=
  DescendantRecurrence.clean (tapeForm Q r (f Q r) xs) (S R N 1 Q r) (2^exponent R N)
    q s.val (children R N) (badNat bad Q r xs)

def failed {n q : ℕ} (R : Row) (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : Prop :=
  direct R N f Q r s xs ∨ (clean R N f bad Q r s xs).card<μ R N f Q r s/4

def localDebt {n q : ℕ} (R : Row) (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :=
  let F := tapeForm Q r (f Q r) xs
  parentCoefficient R N q*
    ∑p∈children R N,∑t∈range p,if badNat bad Q r xs p t then
      (FieldIncidences.X F (S R N 1 Q r) (2^exponent R N) q s.val p t:ℝ) else 0

theorem atRoot {R : Row} {N n q Q r : ℕ} [Fact q.Prime]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Status R N) (s : ZMod q)
    (xs : List (Option ℤ)) (len : xs.length=n+2) (mark : FifthIncomingPublic.marked Q r (f Q r) s xs)
    (τp : 0<own R N q 1)
    (μlow : ¬deficiency R N Q r s → meanFloorConstant*own R N q 1≤μ R N f Q r s) :
    (if failed R N f bad Q r s xs then (1:ℝ)/(q:ℝ) else 0)≤
    (if direct R N f Q r s xs then (1:ℝ)/(q:ℝ) else 0)+AuxiliaryCleanSource.charge*localDebt R N f bad Q r s xs := by

  let F := tapeForm Q r (f Q r) xs
  let U := S R N 1 Q r
  let g := μ R N f Q r s
  let c := meanFloorConstant
  let τ := own R N q 1
  let Ld := ∑p∈children R N,∑t∈range p,if badNat bad Q r xs p t then
      (FieldIncidences.X F U (2^exponent R N) q s.val p t:ℝ) else 0
  have cpos := AuxiliarySearchCalibration.meanFloorConstant_pos
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have a0 : 0≤parentCoefficient R N q := one_div_nonneg.mpr (mul_nonneg qp.le τp.le)
  have L0 : 0≤Ld := sum_nonneg (fun p _=>sum_nonneg (fun t _=>by split <;> positivity))
  have debt0 : 0≤AuxiliaryCleanSource.charge*localDebt R N f bad Q r s xs :=
    mul_nonneg charge_pos.le (mul_nonneg a0 L0)
  by_cases dir : direct R N f Q r s xs
  · simp only [failed,dir,true_or,if_true,le_add_iff_nonneg_right]
    exact debt0
  · have crowd : g/2≤((FieldIncidences.candidates F U (2^exponent R N) q s.val).card:ℝ) := by
      have close : |Z R N f Q r s (PhysicalFiniteSampler.decode (n+2) xs)-g|≤g/2 :=
        le_of_not_gt (fun h=>dir (Or.inr h))
      have z := (abs_le.mp close).1
      change g/2≤((FieldIncidences.candidates (tapeForm Q r (f Q r) xs) (S R N 1 Q r) (2^exponent R N) q s.val).card:ℝ)
      dsimp only [S]
      rw [AuxiliaryActualIncidence.candidateCount (f Q r) xs s mark len]
      change g/2≤Z R N f Q r s (PhysicalFiniteSampler.decode (n+2) xs)
      linarith only [z]
    have ref := μlow (fun h=>dir (Or.inl h))
    simp only [failed,dir,false_or,if_false,zero_add]
    split
    next short =>
      have lost := DescendantRecurrence.lost F U (2^exponent R N) q s.val (children R N) (badNat bad Q r xs)
      change _≤(clean R N f bad Q r s xs).card+Ld at lost
      have amount : c*τ/4≤Ld := by linarith only [ref,crowd,short,lost]
      have eq : AuxiliaryCleanSource.charge*(parentCoefficient R N q*(c*τ/4))=1/(q:ℝ) := by
        dsimp only [AuxiliaryCleanSource.charge,parentCoefficient,c,τ]
        field_simp [cpos.ne',τp.ne',qp.ne'] <;> ring
      rw [←eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left amount a0) charge_pos.le
    next => exact debt0

theorem directOriginal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (isInternal : R.source=false) :
    ∀ᶠ N : ℕ in atTop,∀(n q : ℕ) [Fact q.Prime],n+2=degree d N →
    alphabet mainD a N≤q → q≤parentCap R N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size),
    let u := AuxiliaryActualRootLaw.sampler N large
    let M := height d N
    let f := base.form
    markedMean u M f (fun Q r (s : ZMod q) xs=>if direct R N f Q r s xs then 1 else 0)≤
      (96+AuxiliaryObservedHalfTail.constant 1)*(D N)^(-6*B N) := by
  filter_upwards [AuxiliaryObservedTape.rooted rh grh row 1 zero_lt_one,AuxiliaryActualRootLaw.actual rh grh row,
    OriginalWeightedExcess.exponentialReserve 8 0 (71/100) (by norm_num) le_rfl (by norm_num),
    IntegerInputScales.geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1] with N tail rat exp geo B1
  intro n q inst deg qlo qhi rough B₂ mon irr bd base large u M f
  have req : requests R N q 1 := by
    simp only [requests,isInternal,Bool.false_eq_true,if_false]
    exact ⟨True.intro,qhi⟩
  let C := AuxiliaryObservedHalfTail.constant 1
  let δ := (D N)^(-6*B N)
  let I := fun Q r (s : ZMod q) (_ : List (Option ℤ))=>if deficiency R N Q r s then (1:ℝ) else 0
  let J := fun Q r (s : ZMod q) xs=>if μ R N f Q r s/2 <
    |Z R N f Q r s (PhysicalFiniteSampler.decode (n+2) xs)-μ R N f Q r s| then (1:ℝ) else 0
  have bound := orderedOnMarks u M f (fun Q r (s : ZMod q) xs=>if direct R N f Q r s xs then 1 else 0)
    (fun Q r s xs=>I Q r s xs+J Q r s xs) (by
      intro Q _ r _ s xs _
      by_cases h₁ : deficiency R N Q r s <;>
        by_cases h₂ : μ R N f Q r s/2 <
          |Z R N f Q r s (PhysicalFiniteSampler.decode (n+2) xs)-μ R N f Q r s| <;>
        norm_num [direct,I,J,h₁,h₂])
  rw [addOnMarks] at bound
  have x := (rat q 1 (by decide) (Nat.coprime_one_left q) qlo req large n f).1
  have rr : markedMean u M f I≤96*δ := x.trans
    (mul_le_mul_of_nonneg_left ((by simpa only [add_zero,neg_mul] using exp : _≤(D N)^(-8*B N)).trans
      (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1]))) (by norm_num))
  have t := (tail n q 1 deg (by decide) (Nat.coprime_one_right N) (Nat.coprime_one_left q)
    qlo req rough B₂ mon irr bd base .ordinary large).1
  exact bound.trans ((add_le_add rr t).trans_eq (by dsimp only [C,δ];ring))


def inherited {n : ℕ} (R : Row) (N : ℕ) (J : Finset ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (Q r : ℕ) (xs : List (Option ℤ)) :=
  ∑q : Child R N,∑t : ZMod q.val,if FifthIncomingPublic.marked Q r (f Q r) t xs then
    if bad q Q r t xs then ∑k∈J,bandCount R N k f (fun _ _ _ _ _=>True) Q r t xs else 0
  else 0

private theorem swap {ι α : Type*} {β : α→Type*} [Fintype α] [∀a,Fintype (β a)]
    (S : Finset ι) (g : ι→(a : α)→β a→ℝ) :
    (∑i∈S,∑a,∑b,g i a b)=∑a,∑b,∑i∈S,g i a b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

private theorem parentSum (k : ℕ) (g : ℕ→ℕ→ℝ) :
    (∑l : Parent k,∑s : ZMod l.val,g l.val s.val)=
      ∑l∈band k,∑t∈range l,g l t := by
  rw [show (univ : Finset (Parent k))=(band k).attach from Finset.univ_eq_attach _]
  rw [←sum_attach (band k) (fun l=>∑t∈range l,g l t)]
  apply sum_congr rfl
  intro l _
  rw [←rangeSum]
  apply sum_congr rfl
  intro t ht
  rw [ZMod.val_natCast_of_lt (mem_range.mp ht)]

private theorem coefficientNonneg (R : Row) (N l : ℕ) : 0≤parentCoefficient R N l := by
  apply one_div_nonneg.mpr
  have m0 : 0≤AuxiliaryTwentyReferences.ref R N l 1 := by
    unfold AuxiliaryTwentyReferences.ref AuxiliaryTaggedPopulation.reference
    positivity
  have r0 : 0≤AuxiliaryNativeWeights.reference R N l := PhysicalPointTest.refNonneg (.ordinary (e:=exponent R N)) _ 1
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg m0 r0)

theorem exchange {R : Row} {N n Q r : ℕ} (J : Finset ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Status R N) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (Qq : ∀q : Child R N,Q.Coprime q.val) (Nq : ∀q : Child R N,¬q.val∣N)
    (anchor : FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    (∑k∈J,∑l : Parent k,∑s : ZMod l.val,if FifthIncomingPublic.marked Q r (f Q r) s xs then
      localDebt R N f bad Q r s xs else 0)≤ inherited R N J f bad Q r xs := by
  let F := tapeForm Q r (f Q r) xs
  let S₀ := S R N 1 Q r
  let X := fun l s q t=>(FieldIncidences.X F S₀ (2^exponent R N) l s q t:ℝ)
  let a := parentCoefficient R N
  let U (l : ℕ) (s : ZMod l) (q : Child R N) (t : ZMod q.val) :=
    if FifthIncomingPublic.marked Q r (f Q r) s xs then
      if bad q Q r t xs then a l*X l s.val q.val t.val else 0
    else 0
  have shape (l : ℕ) (s : ZMod l) :
      (if FifthIncomingPublic.marked Q r (f Q r) s xs then localDebt R N f bad Q r s xs else 0)=
      ∑q : Child R N,∑t : ZMod q.val,U l s q t := by
    by_cases m : FifthIncomingPublic.marked Q r (f Q r) s xs
    · rw [if_pos m]
      unfold localDebt
      change a l*(∑q∈children R N,∑t∈range q,if badNat bad Q r xs q t then X l s.val q t else 0)=_
      rw [sumBad bad Q r xs (X l s.val),mul_sum]
      simp_rw [U,if_pos m,mul_sum,mul_ite,mul_zero]
    · simp [U,m]
  simp_rw [shape]
  have commute :
      (∑k∈J,∑l : Parent k,∑s : ZMod l.val,∑q : Child R N,∑t : ZMod q.val,U l.val s q t)=
      ∑q : Child R N,∑t : ZMod q.val,∑k∈J,∑l : Parent k,∑s : ZMod l.val,U l.val s q t := by
    calc
      _ = ∑k∈J,∑l : Parent k,∑q : Child R N,∑t : ZMod q.val,∑s : ZMod l.val,U l.val s q t :=
        sum_congr rfl (fun _ _ => sum_congr rfl (fun l _=>swap univ (fun s q t=>U l.val s q t)))
      _ = ∑k∈J,∑q : Child R N,∑t : ZMod q.val,∑l : Parent k,∑s : ZMod l.val,U l.val s q t :=
        sum_congr rfl (fun k _=>swap (univ : Finset (Parent k)) (fun l q t=>∑s : ZMod l.val,U l.val s q t))
      _ = _ := swap J (fun k q t=>∑l : Parent k,∑s : ZMod l.val,U l.val s q t)
  rw [commute]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro t _
  have individual (k : ℕ) (l : Parent k) (s : ZMod l.val) :
      U l.val s q t≤ if FifthIncomingPublic.marked Q r (f Q r) t xs then if bad q Q r t xs then
        a l.val*X l.val s.val q.val t.val else 0 else 0 := by
    by_cases m : FifthIncomingPublic.marked Q r (f Q r) s xs
    · by_cases ht : FifthIncomingPublic.marked Q r (f Q r) t xs
      · simp only [U,if_pos m,if_pos ht,le_refl]
      · have z : X l.val s.val q.val t.val=0 := by
          by_contra ne
          have pos := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ne)
          have full := ((FifthIncomingDebit.markSupport (f Q r) s m.1 len).mp m).1
          exact ht (AuxiliaryActualIncidence.completeChild (f Q r) S₀ (2^exponent R N) s.val t xs len full
            (Qq q) (Nq q) anchor (Nat.cast_pos.mp pos))
        simp only [U,if_pos m,if_neg ht,z,mul_zero,ite_self,le_refl]
    · simp only [U,if_neg m]
      split
      · split
        · exact mul_nonneg (coefficientNonneg R N l.val) (Nat.cast_nonneg _)
        · exact le_rfl
      · exact le_rfl
  apply (sum_le_sum (fun k _=>sum_le_sum (fun l _=>sum_le_sum (fun s _=>individual k l s)))).trans_eq
  by_cases m : FifthIncomingPublic.marked Q r (f Q r) t xs
  · by_cases h : bad q Q r t xs
    · simp only [if_pos m,if_pos h]
      apply sum_congr rfl
      intro k _
      unfold bandCount
      simp only [Finset.filter_true]
      exact parentSum k (fun l s=>a l*X l s q.val t.val)
    · simp only [if_pos m,if_neg h,sum_const_zero]
  · simp only [if_neg m,sum_const_zero]

def directMass {n : ℕ} (R : Row) (N : ℕ) (J : Finset ℕ) (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :=
  ∑k∈J,∑l : Parent k,markedMean u (height d N) f (fun Q r (s : ZMod l.val) xs=>
    if direct R N f Q r s xs then (1:ℝ)/(l.val:ℝ) else 0)

def failedMass {n : ℕ} (R : Row) (N : ℕ) (J : Finset ℕ) (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Status R N) :=
  ∑k∈J,∑l : Parent k,markedMean u (height d N) f (fun Q r (s : ZMod l.val) xs=>
    if failed R N f bad Q r s xs then (1:ℝ)/(l.val:ℝ) else 0)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (isInternal : R.source=false) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=degree d N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    (∀q : Child R N,¬q.val∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size)
      (bad : Status R N) (J : Finset ℕ),J⊆active R N →
    let u := AuxiliaryActualRootLaw.sampler N large
    let M := height d N
    let f := base.form
    failedMass R N J u f bad≤
      (J.card:ℝ)*(96+AuxiliaryObservedHalfTail.constant 1)*(D N)^(-6*B N)+
      AuxiliaryCleanSource.charge*((J.card:ℝ)*∑q : Child R N,AuxiliarySameFieldIncoming.constant N q.val*sqrt (childMass (M:=M) u f (bad q))) := by
  filter_upwards [directOriginal rh grh row isInternal,AuxiliarySearchCalibration.ordinaryMean rh grh row,
    AuxiliarySameFieldIncoming.internal rh grh row isInternal,
    AuxiliaryActualBudget.space mainD 2048 constants.2.2.1 (by norm_num),
    requestCaps row,rowCuts row,geometry] with N directBound meanFloor incoming space caps cuts geo
  intro n deg rough noDiv B₂ mon irr bd base large bad J sub u M f
  let L := fun Q r xs=>∑k∈J,∑l : Parent k,∑s : ZMod l.val,
    if FifthIncomingPublic.marked Q r (f Q r) s xs then if failed R N f bad Q r s xs then (1:ℝ)/(l.val:ℝ) else 0 else 0
  let O := fun Q r xs=>∑k∈J,∑l : Parent k,∑s : ZMod l.val,
    if FifthIncomingPublic.marked Q r (f Q r) s xs then if direct R N f Q r s xs then (1:ℝ)/(l.val:ℝ) else 0 else 0
  have parent (k : ℕ) (hk : k∈J) (l : Parent k) : alphabet mainD a N≤l.val ∧ l.val≤parentCap R N := by
    have e := bandEdges (sub hk)
    have z := mem_Ioc.mp (mem_filter.mp l.property).1
    exact ⟨(cuts.1.trans e.1).trans z.1.le,z.2.trans e.2⟩
  have point (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (xs : List (Option ℤ))
      (len : xs.length=n+2) : L Q r xs≤O Q r xs+AuxiliaryCleanSource.charge*inherited R N J f bad Q r xs := by
    have Qq (q : Child R N) : Q.Coprime q.val := by
      have qreq : requests R N q.val 1 := by
        simp only [requests,isInternal,Bool.false_eq_true,if_false]
        exact ⟨True.intro,(childBounds q).2.trans cuts.2⟩
      have pr : q.val.Prime := Fact.out
      have upper := ((caps q.val 1 pr.pos (by decide) qreq).2.1.trans space.2).trans_lt (fieldPrimeData hQ).2.1
      exact (Nat.coprime_primes (fieldPrimeData hQ).1 pr).mpr upper.ne'
    have individual (k : ℕ) (hk : k∈J) (l : Parent k) (s : ZMod l.val) :
        (if FifthIncomingPublic.marked Q r (f Q r) s xs then if failed R N f bad Q r s xs then (1:ℝ)/(l.val:ℝ) else 0 else 0)≤
        (if FifthIncomingPublic.marked Q r (f Q r) s xs then if direct R N f Q r s xs then (1:ℝ)/(l.val:ℝ) else 0 else 0)+
        AuxiliaryCleanSource.charge*(if FifthIncomingPublic.marked Q r (f Q r) s xs then localDebt R N f bad Q r s xs else 0) := by
      by_cases mark : FifthIncomingPublic.marked Q r (f Q r) s xs
      · simp only [if_pos mark]
        have pr : l.val.Prime := Fact.out
        obtain ⟨lo,hi⟩ := parent k hk l
        have req : requests R N l.val 1 := by simp only [requests,isInternal,Bool.false_eq_true,if_false];exact ⟨True.intro,hi⟩
        have law := meanFloor n l.val 1 deg (by decide) (Nat.coprime_one_right N)
          (Or.inr ⟨pr,lo⟩) req rough B₂ mon irr bd base
        have pos := (exp_pos _).trans_le law.1
        exact atRoot f bad s xs len mark pos (fun h=>law.2 Q hQ r hr s (Or.inr mark.1) (le_of_not_gt h))
      · simp only [if_neg mark,mul_zero,zero_add,le_refl]
    have sumLoss := sum_le_sum (s:=J) (fun k hk=>sum_le_sum (s:=(univ : Finset (Parent k))) (fun l _=>
      sum_le_sum (s:=(univ : Finset (ZMod l.val))) (fun s _=>individual k hk l s)))
    simp only [sum_add_distrib,←mul_sum] at sumLoss
    exact sumLoss.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (exchange J f bad xs len Qq noDiv (base.valid Q hQ r hr).2.2.2.1) charge_pos.le) _)
  have integrated := mono u M (n+2) point
  rw [AuxiliaryCleanTape.add,AuxiliaryCleanTape.scale] at integrated
  have leftEq : tapeMean u M (n+2) L=failedMass R N J u f bad := by
    dsimp only [L,failedMass]
    simp only [tapeMean,vectorSum,originalSum,markedMean,M]
  have dirEq : tapeMean u M (n+2) O=directMass R N J u f := by
    dsimp only [O,directMass]
    simp only [tapeMean,vectorSum,originalSum,markedMean,M]
  rw [leftEq,dirEq] at integrated
  have directCharge : directMass R N J u f≤(J.card:ℝ)*(96+AuxiliaryObservedHalfTail.constant 1)*(D N)^(-6*B N) := by
    let C := (96+AuxiliaryObservedHalfTail.constant 1)*(D N)^(-6*B N)
    have c0 : 0≤C := mul_nonneg (add_nonneg (by norm_num)
      (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _)))) (rpow_nonneg (zero_le_one.trans geo.1) _)
    have each (k : ℕ) (hk : k∈J) : (∑l : Parent k,markedMean u M f (fun Q r (s : ZMod l.val) xs=>
        if direct R N f Q r s xs then (1:ℝ)/(l.val:ℝ) else 0))≤C := by
      have z (l : Parent k) (_ : l∈(univ : Finset (Parent k))) :
          markedMean u M f (fun Q r (s : ZMod l.val) xs=>if direct R N f Q r s xs then (1:ℝ)/(l.val:ℝ) else 0)
            ≤(1/(l.val:ℝ))*C := by
        have eq : (fun Q r (s : ZMod l.val) xs=>if direct R N f Q r s xs then (1:ℝ)/(l.val:ℝ) else 0)=
            (fun Q r (s : ZMod l.val) xs=>(1/(l.val:ℝ))*(if direct R N f Q r s xs then 1 else 0)) := by
          funext Q r s xs
          split <;> simp
        rw [eq,scaleOnMarks]
        obtain ⟨lo,hi⟩ := parent k hk l
        exact mul_le_mul_of_nonneg_left (directBound n l.val deg lo hi rough B₂ mon irr bd base large)
          (one_div_nonneg.mpr (Nat.cast_nonneg _))
      apply (sum_le_sum z).trans
      rw [←sum_mul]
      apply mul_le_of_le_one_left c0
      rw [show (univ : Finset (Parent k))=(band k).attach from Finset.univ_eq_attach _]
      exact (sum_attach (band k) (fun l : ℕ=>(1:ℝ)/(l:ℝ))).trans_le (AuxiliaryIncomingReferenceBudget.harmonic k)
    exact (sum_le_sum each).trans_eq (by rw [sum_const,nsmul_eq_mul];dsimp only [C];ring)
  have debit : tapeMean u M (n+2) (inherited R N J f bad)≤
      (J.card:ℝ)*∑q : Child R N,AuxiliarySameFieldIncoming.constant N q.val*sqrt (childMass (M:=M) u f (bad q)) := by
    unfold inherited
    rw [AuxiliaryCleanTape.sum,mul_sum]
    apply sum_le_sum
    intro q _
    rw [AuxiliaryCleanTape.marked]
    exact (incoming n q.val deg (childBounds q).1 (childBounds q).2 rough B₂ mon irr bd base large (bad q) _ J sub).trans_eq
      (mul_assoc _ _ _)
  exact integrated.trans (add_le_add directCharge (mul_le_mul_of_nonneg_left debit charge_pos.le))

end AuxiliaryCleanInternal
#print axioms AuxiliaryCleanInternal.atRoot
#print axioms AuxiliaryCleanInternal.directOriginal

#print axioms AuxiliaryCleanInternal.original
