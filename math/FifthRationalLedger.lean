module

public import FifthSignedSourceWord
public import MainInternalSignedRational

@[expose] public section

/-! Astra 6.2. The full committed fifth-source word, including its actual
internal continuations, has the signed modular identity for the private tag. -/
noncomputable section
namespace FifthRationalLedger
open Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule
open FifthPrintedStoppedSource FifthRecursiveSourceChildren FifthRecursiveSourceExecution FifthSignedSourceWord
open MainInternalChildLoop MainInternalSignedRational MainInternalRequestLoop
open MainParentChildIncidences (tapeForm)
open MainInternalRecursiveExecution (Recognizers)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
universe u

def evalAtom (N Q r : ℕ) (a : Atom) : ZMod N :=
  (a.point.1:ZMod N)-(a.point.2:ZMod N)*PublicAnchorGuards.point N r Q

def evalCorrection (N Q : ℕ) (a : Atom) : ZMod N :=
  -(Q:ZMod N)*(SmallPart.value a.rational : ZMod N)⁻¹

def fieldValue (N Q r : ℕ) (W : Word) : ZMod N := (W.map (evalAtom N Q r)).prod

def rationalValue (N Q : ℕ) (W : Word) : ZMod N := (W.map (evalCorrection N Q)).prod

def correctionEntries {n : ℕ} (W : StampedWord n) : List (RationalKey×ℤ) :=
  (W.word.map (correction W.fieldOccurrence)).flatten

def exponent (entries : List (RationalKey×ℤ)) (key : RationalKey) : ℤ :=
  (entries.map fun (entry,e)=>if key=entry then e else 0).sum

/-- A decorated denominator is confined to its own field occurrence even
when the numerical sampling primes happen to agree. -/
theorem correctionDenominator (i j : ℕ) (a : Atom) :
    exponent (correction i a) (.denominator j)=if i=j then 1 else 0 := by
  have entries : (a.rational.map (fun (p,e)=>(RationalKey.prime p,-(e:ℤ))) |>.map
      (fun (key,e)=>if RationalKey.denominator j=key then e else 0)).sum=0 := by
    induction a.rational with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨p,e⟩ := head
      simpa only [List.map_cons,List.sum_cons,if_neg (show RationalKey.denominator j ≠ RationalKey.prime p by intro eq; cases eq),zero_add] using ih
  simp only [exponent,correction,List.map_cons,List.sum_cons,RationalKey.noConfusion,if_false,
    RationalKey.denominator.injEq,entries,add_zero,zero_add]
  by_cases equal : i=j
  · subst j
    simp
  · simp [equal,Ne.symm equal]

private theorem internalResidue {N Q r : ℕ} [NeZero N] (a : Atom) (h : ValidRational N Q r a)
    (rle : y N≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (qU : IsUnit (Q:ZMod N)) : IsUnit (evalAtom N Q r a) ∧ evalCorrection N Q a * evalAtom N Q r a=1 := by
  let u := SmallPart.value a.rational
  have positive := h.1
  have order : Q*a.point.1≤r*a.point.2 := by omega
  have eq : Q*a.point.1+1*u=r*a.point.2 := by
    dsimp only [u]
    rw [one_mul,h.2.2,Nat.add_sub_of_le order]
  have sm : SmoothIntervals.smooth (y N) u := by
    dsimp only [u]
    rw [h.2.2]
    exact FifthPrintedGateWiring.acceptsSmooth h
  have uc : u.Coprime N := PublicAnchorGuards.coprime_of_smooth_rough _ _ _
    (fun q pr d=>(Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm q pr d)).trans rle)
    (fun q pr d=>lt_of_not_ge (fun ld=>rough q pr ld d))
  simpa only [evalAtom,evalCorrection,Nat.cast_one] using
    sourceResidue a.point eq qU ((ZMod.isUnit_iff_coprime u N).mpr uc)
      (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1:ZMod N)))

private theorem productOne {α β : Type*} [Monoid β] (f : α→β) :
    ∀ (l : List α), (∀ a∈l,f a=1) → (l.map f).prod=1 := by
  intro l
  induction l with
  | nil => intro _;rfl
  | cons a tl ih =>
    intro unit
    rw [List.map_cons,List.prod_cons,unit a (List.mem_cons_self),one_mul]
    exact ih (fun e em=>unit e (List.mem_cons_of_mem _ em))

private theorem forallWords {qs : List ℕ} {ws : List Word} (rel : ℕ→Word→Prop)
    (h : List.Forall₂ rel qs ws) (ok : ∀q w,rel q w → ∀ a∈w,ValidRational N Q r a) :
    ∀ w∈ws,∀ a∈w,ValidRational N Q r a := by
  induction h with
  | nil => simp
  | @cons q w _ _ success _ ih =>
    intro row belongs a ha
    rcases List.mem_cons.mp belongs with equal | remaining
    · subst row
      exact ok q w success a ha
    · exact ih row remaining a ha

private theorem trailingRationals {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) (W : Word)
    (returned : (FifthRecursiveSourceExecution.runTrial S R fieldBad state bits).2=.row W) :
    ∃ a tail,W=a::tail ∧ ∀ atom∈tail,ValidRational N Q r atom := by
  obtain ⟨v,_,_,completed⟩ := MainReturnedWord.reachedRow _ _ _ _ state bits W returned
  let rat := rationalReport S state v bits.2.1
  let alg := algebraicReport S state v bits.2.1 bits.2.2.1
  let begin := S.enter state v bits.2.1 bits.2.2.1
  let endChildren := descendants R fieldBad v alg.factors begin bits.2.2.2
  change sourceCommit N p v rat alg endChildren.2=.row W at completed
  cases done : endChildren.2 with
  | failed => simp only [done,sourceCommit] at completed <;> contradiction
  | factor d proper => simp only [done,sourceCommit] at completed <;> contradiction
  | row children =>
    let a : Atom := ⟨p,v,rat.factors,alg.factors⟩
    have word : W=a::children.flatten := by
      apply Outcome.row.inj
      simpa only [done,sourceCommit,a] using completed.symm
    let down := fun state q=>dispatch R fieldBad state q (FifthSourceIncidence.pointSlope q v)
    have seen := MainReturnedWord.childRows down (childY N) (ordered (2^baseBits N) fieldBad alg.factors)
      bits.2.2.2 begin children done
    have all : ∀ w∈children,∀ a∈w,ValidRational N Q r a := by
      intro w hw a ha
      have childGood : ∀ q w, (∃ k c,(down k q c).2=.row w) → ∀ a∈w,ValidRational N Q r a := by
        intro q w candidate
        obtain ⟨k,c,out⟩ := candidate
        dsimp only [down,dispatch] at out
        split at out
        · exact internalRational R fieldBad _ _ _ _ _ w out
        · contradiction
      exact forallWords _ seen childGood w hw a ha
    refine ⟨a,children.flatten,word,?_⟩
    intro atom ha
    obtain ⟨w,hw,inside⟩ := List.mem_flatten.mp ha
    exact all w hw atom inside

theorem trialProduct {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} [NeZero N] (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) (W : Word)
    (prime : p.Prime) (ple : p≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (rle : rationalCutoff N≤2^topBits N) (pQ : p<Q) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (qU : IsUnit (Q : ZMod N))
    (returned : (FifthRecursiveSourceExecution.runTrial S R fieldBad state bits).2=.row W) :
    (∀ a∈W,IsUnit (evalAtom N Q r a)) ∧ rationalValue N Q W * fieldValue N Q r W=(p:ZMod N) := by
  obtain ⟨a,tail,Wsplit,_tag,unit,head⟩ := trialHeadResidue S R fieldBad state bits W prime ple rough rle pQ hQ hr qU returned
  obtain ⟨b,rest,shape,rational⟩ := trailingRationals S R fieldBad state bits W returned
  have same := List.cons.inj (Wsplit.symm.trans shape)
  rw [←same.2] at rational
  have every (next : Atom) (mem : next∈tail) :
      IsUnit (evalAtom N Q r next) ∧ evalCorrection N Q next * evalAtom N Q r next=1 :=
    internalResidue next (rational next mem) rle rough qU
  refine ⟨?_,?_⟩
  · intro z hz
    rw [Wsplit] at hz
    rcases List.mem_cons.mp hz with same | tail
    · subst z
      exact unit
    · exact (every z tail).1
  · calc
      _ = (W.map (fun a=>evalCorrection N Q a*evalAtom N Q r a)).prod := by
        rw [List.prod_map_mul]
        rfl
      _ = _ := by
        have q : (tail.map (fun a=>evalCorrection N Q a*evalAtom N Q r a)).prod=1 :=
          productOne _ tail (fun z hz=>(every z hz).2)
        rw [Wsplit,List.map_cons,List.prod_cons,q,mul_one]
        exact head

/-- The product identity is carried by the actual retained field-stamped
record, including every internal atom after the source head. -/
theorem returnedProduct {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} [NeZero N] (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (fieldOccurrence : ℕ)
    (reserve : ℚ) (state : H) (bits : List (SourceBlock N p Q r GR GA)) (out : StampedWord n)
    (prime : p.Prime) (ple : p≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (rle : rationalCutoff N≤2^topBits N) (pQ : p<Q) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (qU : IsUnit (Q : ZMod N))
    (returned : (FifthSignedSourceWord.run S R fieldBad fieldOccurrence reserve bits state).2=.row out) :
    (∀ a∈out.word,IsUnit (evalAtom N out.Q out.r a)) ∧
      rationalValue N out.Q out.word * fieldValue N out.Q out.r out.word=(out.sourcePrime:ZMod N) := by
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
    exact trialProduct S R fieldBad k b W prime ple rough rle pQ hQ hr qU trialRow

/-- The reserved denominator column is counted by field occurrence, so two
fields with equal numerical sampling primes still have distinct columns. -/
theorem wordDenominator {n : ℕ} (out : StampedWord n) (j : ℕ) :
    exponent (correctionEntries out) (.denominator j)=if out.fieldOccurrence=j then (out.word.length:ℤ) else 0 := by
  let i := out.fieldOccurrence
  have count (words : Word) : exponent (words.map (correction i)).flatten (.denominator j)=
      if i=j then (words.length:ℤ) else 0 := by
    induction words with
    | nil => simp [exponent]
    | cons a words ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_cons]
      have add : exponent (correction i a ++ (words.map (correction i)).flatten) (.denominator j) =
          exponent (correction i a) (.denominator j)+exponent (words.map (correction i)).flatten (.denominator j) := by
        simp only [exponent,List.map_append,List.sum_append]
      rw [add,correctionDenominator,ih]
      by_cases eq : i=j <;> simp [eq,add_comm]
  exact count out.word
end FifthRationalLedger
#print axioms FifthRationalLedger.correctionDenominator
#print axioms FifthRationalLedger.trialProduct


#print axioms FifthRationalLedger.returnedProduct
#print axioms FifthRationalLedger.wordDenominator
