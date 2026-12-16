module

public import FifthRationalLedger
public import MainReturnedIdealParity

@[expose] public section

/-! Astra 6.2. The actually committed fifth source cancels every
above-base good ideal key in its own field. -/
noncomputable section
namespace FifthReturnedIdealParity
open Finset FifthWindowCase FifthIncomingNormalization MainRoutedSchedule
open FifthOwnRationalPopulation (rationalCutoff)
open FifthPrintedStoppedSource FifthRecursiveSourceChildren FifthRecursiveSourceExecution FifthSignedSourceWord
open MainInternalChildLoop MainInternalRequestLoop MainWordIdealParity
open FifthPrintedGateWiring (Report accepts rawChecks rationalArgument algebraicArgument)
open FifthOwnRawSearch (ranks)
open FifthSourceIncidence (pointSlope)
open MainParentChildIncidences (tapeForm)
open MainInternalRecursiveExecution (Recognizers)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
universe u

/-- A successful source records one verified norm and the ordered words
returned by the exact child requests issued from that point. -/
theorem childTrace {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) (W : Word)
    (result : (runTrial S R fieldBad state bits).2=.row W) :
    ∃(v : Point) (words : List Word),
      ranks (MainRoutedRaw.domain N 4 p Q r) bits.1=some v ∧ rawChecks v ∧
      let rat := rationalReport S state v bits.2.1
      let alg := algebraicReport S state v bits.2.1 bits.2.2.1
      accepts (rationalCutoff N) (rationalArgument p Q r v) rat.factors ∧
      accepts (childCeiling N 4) (algebraicArgument n Q r f xs v) alg.factors ∧
      W=⟨p,v,rat.factors,alg.factors⟩::words.flatten ∧
      List.Forall₂ (fun (q : ℕ) (word : Word)=>∃k coords,
        (dispatch R fieldBad k q (pointSlope q v) coords).2=.row word)
        (ordered (2^baseBits N) fieldBad alg.factors) words := by
  obtain ⟨v,rank,verified,completed⟩ := MainReturnedWord.reachedRow _ _ _ _ state bits W result
  let ratFun := rationalReport S
  let algFun := fun k v g (a : GA×SourceTape N Q r GR GA)=>algebraicReport S k v g a.1
  let finish := fun k v g (a : GA×SourceTape N Q r GR GA)=>!(complete S R fieldBad k v (g,a)).2.failedFlag
  have hit : (MainRoutedGate.sourceCall 4 N n p Q r f xs ratFun algFun finish state bits).verified=true := verified
  have report : rawChecks v ∧
      accepts (rationalCutoff N) (rationalArgument p Q r v) (ratFun state v bits.2.1).factors ∧
      accepts (childCeiling N 4) (algebraicArgument n Q r f xs v) (algFun state v bits.2.1 bits.2.2).factors := by
    with_reducible
      exact MainRoutedGate.verifiedReports (win:=4) (N:=N) (p:=p) (Q:=Q) (r:=r) f xs ratFun algFun finish state bits v rank hit
  let rat := ratFun state v bits.2.1
  let alg := algFun state v bits.2.1 bits.2.2
  let start := S.enter state v bits.2.1 bits.2.2.1
  let down := fun k q=>dispatch R fieldBad k q (pointSlope q v)
  let qs := ordered (2^baseBits N) fieldBad alg.factors
  let ended := MainInternalChildLoop.run down (childY N) qs bits.2.2.2 start
  change sourceCommit N p v rat alg ended.2=.row W at completed
  cases done : ended.2 with
  | failed => simp only [done,sourceCommit] at completed <;> contradiction
  | factor d checked => simp only [done,sourceCommit] at completed <;> contradiction
  | row words =>
    have eq : W=⟨p,v,rat.factors,alg.factors⟩::words.flatten := by
      apply Outcome.row.inj
      simpa only [done,sourceCommit] using completed.symm
    have tr := MainReturnedWord.childRows down (childY N) qs bits.2.2.2 start words done
    exact ⟨v,words,rank,report.1,report.2.1,report.2.2,eq,tr⟩

private theorem forall₂_mono_mem {A B : Type*} {P Q : A→B→Prop} {as : List A} {bs : List B}
    (h : List.Forall₂ P as bs) (step : ∀a∈as,∀b,P a b→Q a b) : List.Forall₂ Q as bs := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ chk _ ih =>
    exact .cons (step a (List.mem_cons_self) b chk) (ih (fun a ha => step a (List.mem_cons_of_mem _ ha)))

theorem trialParity {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ)
    (state : H) (bits : SourceBlock N p Q r GR GA) (W : Word)
    (returned : (runTrial S R fieldBad state bits).2=.row W)
    (q : ℕ) (prime : q.Prime) (above : 2^baseBits N<q) (good : ¬(q:ℤ)∣fieldBad) (s : ZMod q) :
    word W q s=0 := by
  obtain ⟨v,words,_,_,_,_,eq,tr⟩ := childTrace S R fieldBad state bits W returned
  let alg := algebraicReport S state v bits.2.1 bits.2.2.1
  let qs := ordered (2^baseBits N) fieldBad alg.factors
  have parity : List.Forall₂ (fun l W=>word W q s=if l=q ∧ pointSlope q v=s then 1 else 0) qs words := by
    refine forall₂_mono_mem tr ?_
    intro l mem w seen
    obtain ⟨k,bits,run⟩ := seen
    have parentHigh := (orderedEntry mem).1
    unfold dispatch at run
    split at run
    · rename_i live
      let key := MainInternalRecursiveEntry.key N l live.1 live.2 (pointSlope l v)
      have boundary := MainReturnedIdealParity.internalParity R fieldBad prime above good s N.size.size
        (firstBits N) key bits k w parentHigh run
      by_cases same : l=q
      · subst l
        letI : NeZero q := ⟨prime.ne_zero⟩
        simpa only [MainReturnedIdealParity.boundary,key,MainInternalRecursiveEntry.key,ZMod.natCast_zmod_val] using boundary
      · simpa only [MainReturnedIdealParity.boundary,key,MainInternalRecursiveEntry.key,same,false_and,if_false] using boundary
    · contradiction
  rw [eq]
  simp only [word,List.map_cons,List.sum_cons,atom]
  exact cancelChildren (2^baseBits N) q fieldBad v alg.factors s above good words parity

theorem returnedParity {N n p Q r : ℕ} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}
    {H GR GA : Type u} (S : SourceRecognizers N n p Q r f xs H GR GA)
    (R : Recognizers N n Q r (tapeForm Q r f xs) H GR GA) (fieldBad : ℤ) (fieldOccurrence : ℕ)
    (reserve : ℚ) (state : H) (bits : List (SourceBlock N p Q r GR GA)) (out : StampedWord n)
    (returned : (FifthSignedSourceWord.run S R fieldBad fieldOccurrence reserve bits state).2=.row out)
    (q : ℕ) (prime : q.Prime) (above : 2^baseBits N<q) (good : ¬(q:ℤ)∣fieldBad) (s : ZMod q) :
    word out.word q s=0 := by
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
    exact trialParity S R fieldBad k b W trialRow q prime above good s

end FifthReturnedIdealParity
#print axioms FifthReturnedIdealParity.childTrace
#print axioms FifthReturnedIdealParity.returnedParity
