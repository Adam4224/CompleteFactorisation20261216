module

public import AuxiliaryRawRank

@[expose] public section

/-! Astra 6.2. Counts and rank-domain witnesses on one actual
nonfailed auxiliary source tape or one marked internal tape. -/
noncomputable section
namespace AuxiliaryGoodCellCounts
open Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliarySameFieldIncoming (S)
open MainParentChildIncidences (tapeForm)
open FifthChildRationalPopulation (rankSpace rawBox)
open AuxiliaryCleanTape (Status)
open scoped Classical BigOperators
set_option maxHeartbeats 4700000
set_option maxRecDepth 10000

theorem ownCounts {R : Row} {N n p Q r : ℕ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Status R N) (xs : List (Option ℤ)) (μpos : 0<AuxiliaryCleanSource.μ R N p f Q r)
    (good : ¬AuxiliaryCleanSource.failed R N p f bad Q r xs) :
    let μ := AuxiliaryCleanSource.μ R N p f Q r
    let Z := FieldIncidences.candidates (tapeForm Q r (f Q r) xs) (S R N p Q r) (2^exponent R N) 1 0
    let C := AuxiliaryCleanSource.clean R N p f bad Q r xs
    ¬AuxiliaryCleanSource.deficiency R N p Q r ∧ μ/4≤(C.card:ℝ) ∧ (Z.card:ℝ)≤3*μ/2 ∧ C⊆Z := by
  intro μ Z C
  have dir : ¬AuxiliaryCleanSource.direct R N p f Q r xs := fun h=>good (Or.inl h)
  have deficiency : ¬AuxiliaryCleanSource.deficiency R N p Q r := fun h=>dir (Or.inl h)
  have clean : μ/4≤(C.card:ℝ) := le_of_not_gt (fun h=>good (Or.inr h))
  have close : |DyadicSearchLaw.completed (AuxiliaryCleanSource.Z R N p f Q r) xs-μ|≤μ/2 :=
    le_of_not_gt (fun h=>dir (Or.inr h))
  have full : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra! err
    dsimp only [DyadicSearchLaw.completed] at close
    rw [if_neg err,zero_sub,abs_neg,abs_of_pos μpos] at close
    linarith only [μpos,close]
  have e : (Z.card:ℝ)=DyadicSearchLaw.completed (AuxiliaryCleanSource.Z R N p f Q r) xs := by
    unfold DyadicSearchLaw.completed
    rw [if_pos full]
    dsimp only [Z,S,AuxiliaryCleanSource.Z]
    rw [AuxiliaryActualIncidence.ownCount]
    rfl
  have upp := (abs_le.mp close).2
  rw [←e] at upp
  refine ⟨deficiency,clean,by linarith only [upp],?_⟩
  exact filter_subset _ _

theorem rootCounts {R : Row} {N n q Q r : ℕ} [Fact q.Prime]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Status R N) (s : ZMod q)
    (xs : List (Option ℤ)) (len : xs.length=n+2) (mark : marked Q r (f Q r) s xs)
    (good : ¬AuxiliaryCleanInternal.failed R N f bad Q r s xs) :
    let μ := AuxiliaryCleanInternal.μ R N f Q r s
    let Z := FieldIncidences.candidates (tapeForm Q r (f Q r) xs) (S R N 1 Q r) (2^exponent R N) q s.val
    let C := AuxiliaryCleanInternal.clean R N f bad Q r s xs
    ¬AuxiliaryCleanInternal.deficiency R N Q r s ∧ μ/4≤(C.card:ℝ) ∧ (Z.card:ℝ)≤3*μ/2 ∧ C⊆Z := by
  intro μ Z C
  have dir : ¬AuxiliaryCleanInternal.direct R N f Q r s xs := fun h=>good (Or.inl h)
  have deficiency : ¬AuxiliaryCleanInternal.deficiency R N Q r s := fun h=>dir (Or.inl h)
  have clean : μ/4≤(C.card:ℝ) := le_of_not_gt (fun h=>good (Or.inr h))
  have close : |AuxiliaryCleanInternal.Z R N f Q r s (PhysicalFiniteSampler.decode (n+2) xs)-μ|≤μ/2 :=
    le_of_not_gt (fun h=>dir (Or.inr h))
  have e : (Z.card:ℝ)=AuxiliaryCleanInternal.Z R N f Q r s (PhysicalFiniteSampler.decode (n+2) xs) := by
    dsimp only [Z,S,AuxiliaryCleanInternal.Z]
    rw [AuxiliaryActualIncidence.candidateCount _ xs s mark len]
    rfl
  have upp := (abs_le.mp close).2
  rw [←e] at upp
  refine ⟨deficiency,clean,by linarith only [upp],?_⟩
  exact filter_subset _ _

theorem domain {q p y M V Q r : ℕ} (s : ZMod q) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    {P : Finset (ℕ×ℕ)} (poss : P.Nonempty) (dp : 0<p) (dq : 0<q)
    (actual : P=AuxiliaryTaggedPoints.points q p y M V Q r s)
    (t : ZMod (q*p)) (raw : P⊆rawBox (q*p) M V Q r t) :
    (rankSpace (rawBox (q*p) M V Q r t).card:ℝ)≤4*((V:ℝ)^2/((p:ℝ)*q))+2 := by
  obtain ⟨v,vp⟩ := poss
  have tagged : v∈AuxiliaryTaggedPoints.points q p y M V Q r s := actual ▸ vp
  have physical := AuxiliaryTaggedPoints.physical s dp hQ hr tagged
  have prim := (mem_filter.mp physical).2.2.2.2.2.1
  have bound := AuxiliaryRawRank.rankBound (Nat.mul_pos dq dp) t (raw vp) prim
  have cast : (rankSpace (rawBox (q*p) M V Q r t).card:ℝ)≤4*((V^2/(q*p):ℕ):ℝ)+2 := by exact_mod_cast bound
  refine cast.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  have div := (Nat.cast_div_le (α:=ℝ) (m:=V^2) (n:=q*p))
  simpa only [Nat.cast_pow,Nat.cast_mul,mul_comm (q:ℝ)] using div

end AuxiliaryGoodCellCounts
#print axioms AuxiliaryGoodCellCounts.ownCounts
#print axioms AuxiliaryGoodCellCounts.rootCounts
#print axioms AuxiliaryGoodCellCounts.domain
