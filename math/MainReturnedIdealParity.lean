module

public import MainWordIdealParity

@[expose] public section

/-! Astra 6.2. Every successful main internal word has only the requested
high good ideal boundary, on the actual root/slope key. -/
noncomputable section
namespace MainReturnedIdealParity
open Finset MainInternalRecursiveExecution MainInternalRequestLoop MainInternalChildLoop
open MainActualDescentDepth FifthWindowCase FifthIncomingNormalization FifthPrintedStoppedSource
open MainWordIdealParity
open FifthSourceIncidence (pointSlope)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 5700000
universe u

def boundary {N : ℕ} (k : Key N) (p : ℕ) (s : ZMod p) : ZMod 2 :=
  if k.1.val=p ∧ (k.2.val:ZMod p)=s then 1 else 0

private theorem forall₂_mono_mem {A B : Type*} {P Q : A→B→Prop} {as : List A} {bs : List B}
    (h : List.Forall₂ P as bs) (step : ∀a∈as,∀b,P a b→Q a b) : List.Forall₂ Q as bs := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ chk _ ih =>
    exact .cons (step a (List.mem_cons_self) b chk) (ih (fun a ha => step a (List.mem_cons_of_mem _ ha)))

private theorem headParts (root p : ℕ) (v : Point) (s : ZMod p) (rat fs : SmallPart.Factors) :
    atom ⟨root,v,rat,(root,1)::fs⟩ p s =
      (if root=p ∧ pointSlope p v=s then 1 else 0)+(if pointSlope p v=s then (MainInternalRecognizedSearch.ledgerExponent p fs:ZMod 2) else 0) := by
  by_cases eq : root=p <;> by_cases same : pointSlope p v=s <;>
    simp [atom,MainInternalRecognizedSearch.ledgerExponent,eq,same]

private theorem rawBoundary {N Q r e : ℕ} {k : Key N} {p : ℕ} (prime : p.Prime)
    {v : Point} (hv : v∈domain N Q r e k) (s : ZMod p) :
    (if k.1.val=p ∧ pointSlope p v=s then 1 else (0:ZMod 2))=boundary k p s := by
  by_cases root : k.1.val=p
  · subst p
    have raw := (mem_filter.mp hv).2
    have rg : (v.1:ZMod k.1.val)=((k.2.val:ℕ):ZMod k.1.val)*(v.2:ZMod k.1.val) := raw.2.2.2.1
    have nd : ¬k.1.val∣v.2 := raw.2.2.2.2
    have u : IsUnit (v.2:ZMod k.1.val) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((prime.coprime_iff_not_dvd.mpr nd).symm)
    have same : pointSlope k.1.val v=(k.2.val:ZMod k.1.val) := by
      unfold pointSlope
      rw [rg,mul_assoc,ZMod.mul_inv_of_unit _ u,mul_one]
    simp only [boundary,same]
  · simp only [boundary,root,false_and,if_false]

private theorem rankedParity {N n Q r e p : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (key : Key N)
    (prime : p.Prime) (above : 2^baseBits N<p) (good : ¬(p:ℤ)∣fieldBad) (s : ZMod p)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (known : ∀ state q t bits W,2^baseBits N<q→(child state q t bits).2=.row W→
      word W p s=if q=p ∧ (t.val:ZMod p)=s then 1 else 0)
    (bits : Tape (LocalBlock N Q r e GR GA C key) (rawCount N e)) (state : H) (W : Word)
    (returned : (runRanked R fieldBad key child bits state).2=.row W) : word W p s=boundary key p s := by
  unfold runRanked at returned
  obtain ⟨k,u,_,fired⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ returned
  unfold localStep at fired
  obtain ⟨v,rank,_,keep⟩ := MainReturnedWord.reachedRow _ _ _ _ k u W fired
  have onDomain : v∈domain N Q r e key := FifthPrintedGateWiring.decodedInDomain rank
  let a := key.1.val
  let Y := 2^step N e
  let rat := (R.rational e a k v u.2.1).report (y N)
  let alg := (R.algebraic e a k v u.2.1 u.2.2.1).report Y
  let down := fun h q c=>child h q (pointSlope q v) c
  let qs := ordered (2^baseBits N) fieldBad alg.factors
  let start := R.enter e a k v u.2.1 u.2.2.1
  let ended := MainInternalChildLoop.run down Y qs u.2.2.2 start
  change commit N a v rat alg ended.2=.row W at keep
  cases done : ended.2 with
  | failed => simp only [done,commit] at keep <;> contradiction
  | factor d hd => simp only [done,commit] at keep <;> contradiction
  | row words =>
    have line : (⟨a,v,rat.factors,(a,1)::alg.factors⟩::words.flatten : Word)=W := by
      apply Outcome.row.inj
      simpa only [done,commit] using keep
    have children := MainReturnedWord.childRows down Y qs u.2.2.2 start words done
    have parity : List.Forall₂ (fun q W=>word W p s=if q=p ∧ pointSlope p v=s then 1 else 0) qs words := by
      refine forall₂_mono_mem children ?_
      intro q mem w got
      obtain ⟨k',bits',run⟩ := got
      have qA := (orderedEntry mem).1
      have bound := known k' q (pointSlope q v) bits' w qA run
      by_cases root : q=p
      · subst q
        letI : NeZero p:=⟨prime.ne_zero⟩
        simpa only [ZMod.natCast_zmod_val] using bound
      · simpa only [root,false_and,if_false] using bound
    rw [←line]
    have hcons : word (⟨a,v,rat.factors,(a,1)::alg.factors⟩::words.flatten) p s=
        atom ⟨a,v,rat.factors,(a,1)::alg.factors⟩ p s+word words.flatten p s := by
      simp only [word,List.map_cons,List.sum_cons]
    rw [hcons,headParts,add_assoc,cancelChildren _ _ _ _ _ _ above good words parity,add_zero]
    exact rawBoundary prime onDomain s

theorem internalParity {N n Q r p : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (prime : p.Prime) (above : 2^baseBits N<p) (good : ¬(p:ℤ)∣fieldBad) (s : ZMod p) :
    ∀ h e (key : Key N) (bits : FamilyTape N Q r GR GA h e) (state : H) (W : Word),
    2^baseBits N<key.1.val →
    (MainInternalRecursiveExecution.run R fieldBad h e key bits state).2=.row W → word W p s=boundary key p s := by
  intro h
  induction h with
  | zero =>
    intro e key bits state W live returned
    simp only [MainInternalRecursiveExecution.run,if_neg (not_le_of_gt live)] at returned <;> contradiction
  | succ h ih =>
    intro e key bits state W live returned
    by_cases carry : key.1.val≤2^step N e
    · exact ih (step N e) key (bits key).1 state W live (by
        simpa only [MainInternalRecursiveExecution.run,if_neg (not_le_of_gt live),if_pos carry] using returned)
    · let down := fun (k : H) (q : ℕ) (t : ZMod q) (v : FamilyTape N Q r GR GA h (step N e))=>
        if live : q≤2^firstBits N ∧ t.val≤2^firstBits N then
          MainInternalRecursiveExecution.run R fieldBad h (step N e)
            (⟨q,Nat.lt_succ_of_le live.1⟩,⟨t.val,Nat.lt_succ_of_le live.2⟩) v k
        else (k,.failed)
      have checked : (runRanked R fieldBad key down (bits key).2 state).2=.row W := by
        simpa only [MainInternalRecursiveExecution.run,if_neg (not_le_of_gt live),if_neg carry,down] using returned
      apply rankedParity R fieldBad key prime above good s down _ (bits key).2 state W checked
      intro k q t v Ws aq row
      by_cases within : q≤2^firstBits N ∧ t.val≤2^firstBits N
      · let next : Key N := ⟨⟨q,Nat.lt_succ_of_le within.1⟩,⟨t.val,Nat.lt_succ_of_le within.2⟩⟩
        have rd : (MainInternalRecursiveExecution.run R fieldBad h (step N e) next v k).2=.row Ws := by
          simpa only [down,dif_pos within] using row
        have res := ih (step N e) next v k Ws aq rd
        simpa only [boundary,next] using res
      · simp only [down,dif_neg within] at row <;> contradiction

end MainReturnedIdealParity
#print axioms MainReturnedIdealParity.internalParity
