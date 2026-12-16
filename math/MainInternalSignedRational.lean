module

public import MainReturnedWord
public import PublicAnchorGuards

@[expose] public section

/-! Astra 6.2. Every internal atom returned by the executed main recursion
keeps its original, fully verified positive rational cofactor. -/
noncomputable section
namespace MainInternalSignedRational
open Finset MainInternalRecursiveExecution MainInternalRequestLoop MainInternalChildLoop
open MainActualDescentDepth FifthWindowCase FifthIncomingNormalization FifthPrintedStoppedSource
open FifthPrintedGateWiring (accepts)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000
universe u

def ValidRational (N Q r : ℕ) (a : Atom) : Prop :=
  accepts (y N) (r*a.point.2-Q*a.point.1) a.rational

private theorem allReturned {N : ℕ} {H C : Type*} {W : Type*} (child : H→ℕ→C→H×Outcome N W)
    {qs : List ℕ} {words : List W}
    (found : List.Forall₂ (fun q w=>∃k c,(child k q c).2=.row w) qs words) :
    ∀ w∈words,∃q k c,(child k q c).2=.row w := by
  induction found with
  | nil => simp
  | @cons q w _ ws proof _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with equal|inner
    · subst a
      obtain ⟨k,c,done⟩ := proof
      exact ⟨q,k,c,done⟩
    · exact ih a inner

private theorem rankedRational {N n Q r e : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (key : Key N)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (known : ∀ state q t bits W,(child state q t bits).2=.row W→∀ a∈W,ValidRational N Q r a)
    (bits : Tape (LocalBlock N Q r e GR GA C key) (rawCount N e)) (state : H) (W : Word)
    (returned : (runRanked R fieldBad key child bits state).2=.row W) : ∀a∈W,ValidRational N Q r a := by
  unfold runRanked at returned
  obtain ⟨k,u,_,fired⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ returned
  unfold localStep at fired
  obtain ⟨v,rank,verified,keep⟩ := MainReturnedWord.reachedRow _ _ _ _ k u W fired
  let D := domain N Q r e key
  let p := key.1.val
  let Y := 2^step N e
  let rat := (R.rational e p k v u.2.1).report (y N)
  let alg := (R.algebraic e p k v u.2.1 u.2.2.1).report Y
  let down := fun h q c=>child h q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) c
  let qs := ordered (2^baseBits N) fieldBad alg.factors
  let start := R.enter e p k v u.2.1 u.2.2.1
  let ended := MainInternalChildLoop.run down Y qs u.2.2.2 start
  let rFun : H→Point→GR→FifthPrintedGateWiring.Report := fun z v g=>(R.rational e p z v g).report (y N)
  let aFun : H→Point→GR→GA×Tape C Y→FifthPrintedGateWiring.Report :=
    fun z v g j=>(R.algebraic e p z v g j.1).report Y
  let fFun : H→Point→GR→GA×Tape C Y→Bool :=
    fun z v g j=>!(localComplete (e:=e) R fieldBad key child z v (g,j)).2.failedFlag
  have hit : (MainRoutedGate.rankCall D N (y N) Y (fun v=>r*v.2-Q*v.1) (fun v=>FieldIncidences.norm F v/p)
      rFun aFun fFun k u).verified=true := verified
  have head : accepts (y N) (r*v.2-Q*v.1) rat.factors := by
    with_reducible exact (MainRoutedGate.rankVerified D N (y N) Y (fun v=>r*v.2-Q*v.1)
      (fun v=>FieldIncidences.norm F v/p) rFun aFun fFun k u v rank hit).1
  change commit N p v rat alg ended.2=.row W at keep
  cases done : ended.2 with
  | failed => simp only [done,commit] at keep <;> contradiction
  | factor d hd => simp only [done,commit] at keep <;> contradiction
  | row words =>
    have line : (⟨p,v,rat.factors,(p,1)::alg.factors⟩::words.flatten : Word)=W := by
      apply Outcome.row.inj
      simpa only [done,commit] using keep
    have children := MainReturnedWord.childRows down Y qs u.2.2.2 start words done
    intro a ha
    rw [←line] at ha
    rcases List.mem_cons.mp ha with here|later
    · subst a
      exact head
    · obtain ⟨w,mem,inner⟩ := List.mem_flatten.mp later
      obtain ⟨q,k,u,h⟩ := allReturned down children w mem
      exact known k q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) u w h a inner

theorem internalRational {N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) :
    ∀ h e (key : Key N) (bits : FamilyTape N Q r GR GA h e) (state : H) (W : Word),
    (MainInternalRecursiveExecution.run R fieldBad h e key bits state).2=.row W → ∀a∈W,ValidRational N Q r a := by
  intro h
  induction h with
  | zero =>
    intro e key bits state W returned
    by_cases base : key.1.val≤2^baseBits N
    · have eq : []=W := Outcome.row.inj (by simpa only [MainInternalRecursiveExecution.run,if_pos base] using returned)
      rw [←eq]
      simp
    · simp only [MainInternalRecursiveExecution.run,if_neg base] at returned <;> contradiction
  | succ h ih =>
    intro e key bits state W returned
    by_cases base : key.1.val≤2^baseBits N
    · have eq : []=W := Outcome.row.inj (by simpa only [MainInternalRecursiveExecution.run,if_pos base] using returned)
      rw [←eq]
      simp
    · by_cases carry : key.1.val≤2^step N e
      · exact ih (step N e) key (bits key).1 state W (by
          simpa only [MainInternalRecursiveExecution.run,if_neg base,if_pos carry] using returned)
      · let down := fun (k : H) (q : ℕ) (t : ZMod q) (v : FamilyTape N Q r GR GA h (step N e))=>
          if live : q≤2^firstBits N ∧ t.val≤2^firstBits N then
            MainInternalRecursiveExecution.run R fieldBad h (step N e)
              (⟨q,Nat.lt_succ_of_le live.1⟩,⟨t.val,Nat.lt_succ_of_le live.2⟩) v k
          else (k,.failed)
        have checked : (runRanked R fieldBad key down (bits key).2 state).2=.row W := by
          simpa only [MainInternalRecursiveExecution.run,if_neg base,if_neg carry,down] using returned
        apply rankedRational R fieldBad key down _ (bits key).2 state W checked
        intro k q t v Ws row
        by_cases live : q≤2^firstBits N ∧ t.val≤2^firstBits N
        · exact ih (step N e) _ v k Ws (by simpa only [down,dif_pos live] using row)
        · simp only [down,dif_neg live] at row <;> contradiction

end MainInternalSignedRational
#print axioms MainInternalSignedRational.internalRational
