module

public import FifthReturnedIdealParity
public import MainReturnedNormFactors
public import PhysicalPublicPolynomial

@[expose] public section

/-! Astra 6.2. Complete the bridge from the actual stopped fifth-source
word to numerical ideal columns and the signed public row identity. -/
noncomputable section
namespace FifthSourcePublicRow
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingNormalization FifthOwnRationalPopulation
open MainRoutedSchedule FifthPrintedStoppedSource FifthRecursiveSourceChildren FifthRecursiveSourceExecution
open FifthSignedSourceWord FifthReturnedIdealParity FifthRationalLedger MainActualDescentDepth
open MainInternalChildLoop MainInternalRequestLoop MainReturnedNormFactors MainWordIdealParity
open FifthPrintedGateWiring (accepts algebraicArgument)
open MainParentChildIncidences (tapeForm)
open FifthSourceIncidence (pointSlope)
open MainInternalRational (internalWidth)
open MainInternalRecursiveExecution (Recognizers)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 7200000
universe u

private theorem forallReturned {qs : List ℕ} {ws : List Word} (C : Atom→Prop) (rel : ℕ→Word→Prop)
    (h : List.Forall₂ rel qs ws) (ok : ∀q∈qs,∀w,rel q w → ∀ a∈w,C a) :
    ∀ w∈ws,∀ a∈w,C a := by
  induction h with
  | nil => simp
  | @cons q w _ _ success _ ih =>
    intro row belongs a ha
    rcases List.mem_cons.mp belongs with equal | remaining
    · subst row
      exact ok q (List.mem_cons_self) w success a ha
    · exact ih (fun q hm=>ok q (List.mem_cons_of_mem _ hm)) row remaining a ha

theorem trialNorm {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) (W : Word)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (cut : childCeiling N 4=childY N) (width : childY N≤sourceWidth N 4/2)
    (hgap : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → 2^step N e≤ internalWidth N e/2)
    (bounds : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → baseBits N≤step N e ∧ step N e≤e)
    (returned : (runTrial S R fieldBad state bits).2=.row W) :
    ∀ a∈W,ValidNorm (tapeForm Q r f xs) a := by
  obtain ⟨v,words,rank,checks,_,algGood,eq,tr⟩ := childTrace S R fieldBad state bits W returned
  let F := tapeForm Q r f xs
  let alg := (algebraicReport S state v bits.2.1 bits.2.2.1).factors
  have same : F=sampledForm Q r f xs := congrArg (sampledForm Q r f) done.symm
  have exactFactors : accepts (childY N) (FieldIncidences.norm F v) alg := by
    rw [same,←cut]
    exact algGood
  have inside : v∈MainRoutedRaw.domain N 4 p Q r := FifthPrintedGateWiring.decodedInDomain rank
  have large : sourceWidth N 4/2<v.2 := (mem_Ioc.mp (mem_product.mp (mem_filter.mp inside).1).2).1
  intro atom ha
  rw [eq] at ha
  rcases List.mem_cons.mp ha with head|tail
  · subst atom
    exact ⟨checks.2,checks.1.pos,childY N,exactFactors⟩
  · obtain ⟨w,childWord,hasAtom⟩ := List.mem_flatten.mp tail
    have all : ∀ w∈words,∀ a∈w,ValidNorm F a := by
      refine forallReturned _ _ tr ?_
      intro q qmem output proof a hp
      obtain ⟨k,tape,h⟩ := proof
      obtain ⟨_,_,e,entry⟩ := orderedEntry qmem
      obtain ⟨qp,qcap,ep⟩ := exactFactors.2.1 (q,e) entry
      have dv := exactFactors.2.2 ▸ MainTopChildWitness.entryDivides entry ep
      letI : Fact q.Prime := ⟨qp⟩
      have cop : v.2.Coprime q := (primeCoprime qp checks.1 (qcap.trans_lt (width.trans_lt large))).symm
      have root : FieldIncidences.isRoot F q (pointSlope q v).val := (FieldIncidences.rootAtSlope F v cop).mp dv
      unfold dispatch at h
      split at h
      · rename_i ok
        let key := MainInternalRecursiveEntry.key N q ok.1 ok.2 (pointSlope q v)
        have slopeEq : MainInternalRecursiveExecution.slope key=pointSlope q v := ZMod.natCast_zmod_val _
        have root' : FieldIncidences.isRoot F key.1.val (MainInternalRecursiveExecution.slope key).val := by
          rw [slopeEq]
          exact root
        exact internalNorm hgap bounds R fieldBad _ _ key tape k output (le_max_left _ _) le_rfl qp root' h a hp
      · cases h
    exact all w childWord atom hasAtom

private theorem mapEq {A B : Type*} (f g : A→B) (xs : List A)
    (h : ∀a∈xs,f a=g a) : xs.map f=xs.map g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    rw [List.map_cons,List.map_cons,h a (List.mem_cons_self),ih]
    exact fun z hz=>h z (List.mem_cons_of_mem _ hz)

def numericalColumn {d : ℕ} (F : FieldIncidences.Form d) (W : Word) (q : ℕ) (s : ZMod q) : ZMod 2 :=
  (W.map fun a=> if pointSlope q a.point=s then ((FieldIncidences.norm F a.point).factorization q:ZMod 2) else 0).sum

theorem numericalColumn_eq {d : ℕ} (F : FieldIncidences.Form d) (W : Word) (q : ℕ) (s : ZMod q)
    (ok : ∀ a∈W,ValidNorm F a) : numericalColumn F W q s=word W q s := by
  unfold numericalColumn word
  congr 1
  apply mapEq
  intro a ha
  obtain ⟨_,_,Y,report⟩ := ok a ha
  simp only [MainWordIdealParity.atom,MainInternalRecognizedSearch.checkedExponent q Y _ _ report]

theorem returnedNorm (N n p Q r : ℕ) {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (fieldOccurrence : ℕ)
    (reserve : ℚ) (state : H) (bits : List (SourceBlock N p Q r GR GA)) (out : StampedWord n)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (cut : childCeiling N 4=childY N) (width : childY N≤sourceWidth N 4/2)
    (hgap : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → 2^step N e≤ internalWidth N e/2)
    (bounds : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → baseBits N≤step N e ∧ step N e≤e)
    (returned : (FifthSignedSourceWord.run S R fieldBad fieldOccurrence reserve bits state).2=.row out) :
    (∀ a∈out.word,ValidNorm out.form a) ∧
    (∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣fieldBad → ∀s : ZMod q,numericalColumn out.form out.word q s=0) := by
  have same := returnedParity S R fieldBad fieldOccurrence reserve state bits out returned
  unfold FifthSignedSourceWord.run at returned
  simp only [FifthRecursiveSourceTransaction.runView] at returned
  cases row : (FifthRecursiveSourceExecution.run S R fieldBad reserve bits state).2 with
  | failed => simp only [row,stamp] at returned <;> contradiction
  | factor d checked => simp only [row,stamp] at returned <;> contradiction
  | row W =>
    simp only [row,stamp,Outcome.row.injEq] at returned
    subst out
    unfold FifthRecursiveSourceExecution.run at row
    obtain ⟨k,b,_,trialRow⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ row
    have ok := trialNorm S R fieldBad k b W done cut width hgap bounds trialRow
    refine ⟨ok,?_⟩
    intro q qp qa qg s
    rw [numericalColumn_eq _ _ _ _ ok]
    exact same q qp qa qg s

/-- The exact polynomial ideal column used for the public dependency.
The list index retains all repeated occurrences of a physical atom. -/
def publicColumn {d : ℕ} (F : FieldIncidences.Form d) (W : Word) (q : ℕ) (s : ZMod q) : ZMod 2 :=
  (W.map fun a=>if (a.point.2:ZMod q)≠0 ∧ (a.point.1:ZMod q)=(a.point.2:ZMod q)*s then
    ((((PhysicalPublicPolynomial.polynomial F).scaleRoots a.point.2).eval a.point.1).natAbs.factorization q:ZMod 2)
    else 0).sum

theorem publicColumn_eq {d : ℕ} (F : FieldIncidences.Form d) (W : Word) (q : ℕ) (s : ZMod q)
    (prime : q.Prime) (leading : (F (Fin.last d):ZMod q)≠0)
    (ok : ∀ a∈W,ValidNorm F a) : publicColumn F W q s=numericalColumn F W q s := by
  letI : Fact q.Prime := ⟨prime⟩
  have hd : F (Fin.last d)≠0 := fun h=>leading (by simp [h])
  unfold publicColumn numericalColumn
  congr 1
  apply mapEq
  intro a ha
  rw [PhysicalPublicPolynomial.evaluated F hd]
  change (if (a.point.2 : ZMod q)≠0 ∧ (a.point.1 : ZMod q)=(a.point.2 : ZMod q)*s then
    ((FieldIncidences.norm F a.point).factorization q : ZMod 2) else 0) =
    if pointSlope q a.point=s then ((FieldIncidences.norm F a.point).factorization q:ZMod 2) else 0
  by_cases absent : (FieldIncidences.norm F a.point).factorization q=0
  · simp [absent]
  · have bz := PhysicalPublicPolynomial.denominatorGood F a.point prime leading (ok a ha).1 absent
    have diff : (a.point.1:ZMod q)=(a.point.2:ZMod q)*s ↔ pointSlope q a.point=s := by
      constructor
      · intro eq
        unfold pointSlope
        rw [eq,mul_comm (a.point.2:ZMod q),mul_assoc,mul_inv_cancel₀ bz,mul_one]
      · intro eq
        calc
          _ = pointSlope q a.point*(a.point.2:ZMod q) := by
            unfold pointSlope
            rw [mul_assoc,inv_mul_cancel₀ bz,mul_one]
          _ = _ := by rw [eq,mul_comm]
    by_cases tested : pointSlope q a.point=s
    · rw [if_pos tested,if_pos ⟨bz,diff.mpr tested⟩]
    · rw [if_neg tested,if_neg (fun h=>tested (diff.mp h.2))]
/-- The shared numerical norm column is the sum over the actual slope
columns of this field, with every repeated atom occurrence retained. -/
theorem numericalSum {d q : ℕ} [NeZero q] (F : FieldIncidences.Form d) (W : Word) :
    (W.map (fun a=>((FieldIncidences.norm F a.point).factorization q:ZMod 2))).sum =
      ∑ s : ZMod q,numericalColumn F W q s := by
  induction W with
  | nil => simp [numericalColumn]
  | cons a tl ih =>
    simp only [numericalColumn,List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    simp only [numericalColumn] at ih
    rw [←ih]
    have e : (∑ s : ZMod q,if pointSlope q a.point=s then
        ((FieldIncidences.norm F a.point).factorization q:ZMod 2) else 0) =
        ((FieldIncidences.norm F a.point).factorization q:ZMod 2) := by
      rw [sum_eq_single (pointSlope q a.point)]
      · simp
      · intro b _ no
        exact if_neg (Ne.symm no)
      · simp
    rw [e]

/-- At a good high prime the verified ideal keys and the shared norm key
are zero on the entire executed source word. The leading coefficient
is a recorded factor of the field's bad integer. -/
theorem columnsOfReturned {d q : ℕ} (F : FieldIncidences.Form d) (W : Word) (fieldBad : ℤ)
    (prime : q.Prime) (good : ¬(q:ℤ)∣fieldBad) (leadDiv : F (Fin.last d)∣fieldBad)
    (verified : ∀ a∈W,ValidNorm F a) (canceled : ∀s : ZMod q,numericalColumn F W q s=0) :
    (∀s : ZMod q,publicColumn F W q s=0) ∧
    (W.map (fun a=>((FieldIncidences.norm F a.point).factorization q:ZMod 2))).sum=0 := by
  letI : NeZero q := ⟨prime.ne_zero⟩
  have lead : (F (Fin.last d):ZMod q)≠0 := fun h=>good
    (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h).trans leadDiv)
  constructor
  · intro s
    exact (publicColumn_eq F W q s prime lead verified).trans (canceled s)
  · rw [numericalSum]
    exact sum_eq_zero (fun s _=>canceled s)
/-- Both high-column families are zero on the exact committed archive at
all primes outside the field's bad integer. -/
theorem returnedColumns {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (fieldOccurrence : ℕ)
    (reserve : ℚ) (state : H) (bits : List (SourceBlock N p Q r GR GA)) (out : StampedWord n)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (cut : childCeiling N 4=childY N) (width : childY N≤sourceWidth N 4/2)
    (hgap : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → 2^step N e≤ internalWidth N e/2)
    (bounds : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → baseBits N≤step N e ∧ step N e≤e)
    (returned : (FifthSignedSourceWord.run S R fieldBad fieldOccurrence reserve bits state).2=.row out)
    (leadDiv : out.form (Fin.last (n+2))∣fieldBad) :
    (∀ a∈out.word,ValidNorm out.form a) ∧
    ∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣fieldBad →
    (∀s : ZMod q,publicColumn out.form out.word q s=0) ∧
    (out.word.map (fun a=>((FieldIncidences.norm out.form a.point).factorization q:ZMod 2))).sum=0 := by
  have norm := returnedNorm N n p Q r S R fieldBad fieldOccurrence reserve state bits out done cut width hgap bounds returned
  refine ⟨norm.1,?_⟩
  intro q prime above good
  exact columnsOfReturned (q:=q) out.form out.word fieldBad prime good leadDiv norm.1 (norm.2 q prime above good)
end FifthSourcePublicRow
#print axioms FifthSourcePublicRow.trialNorm
#print axioms FifthSourcePublicRow.returnedNorm

#print axioms FifthSourcePublicRow.publicColumn_eq



#print axioms FifthSourcePublicRow.columnsOfReturned


#print axioms FifthSourcePublicRow.returnedColumns
