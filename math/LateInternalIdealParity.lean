module

public import MainReturnedIdealParity
public import LateInternalAtPhysicalRoot
import all LateInternalTrialBridge
import all MainReturnedIdealParity

@[expose] public section

/-! Astra 6.2. Every successful main internal word has only the requested
high good ideal boundary, on the actual root/slope key. -/
noncomputable section
namespace LateInternalIdealParity
open Finset MainInternalRequestLoop MainInternalChildLoop
open MainInternalRecursiveExecution (Recognizers)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry
open LateInternalRanked (domain LocalBlock)
open LateInternalStopped (childrenRoom rawCount algCount candCount)
open LateInternalRecursiveMachine (Key FamilyTape legal)
open LateInternalRecursiveMachine (keyAt)
open private countedEq from LateInternalTrialBridge
open private forall₂_mono_mem headParts from MainReturnedIdealParity
open MainActualDescentDepth FifthWindowCase FifthIncomingNormalization FifthPrintedStoppedSource
open MainWordIdealParity
open FifthSourceIncidence (pointSlope)
open scoped Classical
set_option maxRecDepth 28000
set_option maxHeartbeats 12500000
universe u

def boundary {k N : ℕ} (key : Key k N) (p : ℕ) (s : ZMod p) : ZMod 2 :=
  if key.1.val=p ∧ (key.2.val:ZMod p)=s then 1 else 0

private theorem slopeOfUnit {p : ℕ} {a b s : ZMod p} (eq : a=s*b) (u : IsUnit b) : a*b⁻¹=s := by
  rw [eq,mul_assoc,ZMod.mul_inv_of_unit _ u,mul_one]
private theorem rawBoundary {k N Q r e : ℕ} {key : Key k N} {p : ℕ} (prime : p.Prime)
    {v : Point} (hv : v∈domain k N e Q r key.1.val key.2) (s : ZMod p) :
    (if key.1.val=p ∧ pointSlope p v=s then 1 else (0:ZMod 2))=boundary key p s := by
  by_cases root : key.1.val=p
  · subst p
    letI : NeZero key.1.val := ⟨prime.ne_zero⟩
    have raw := (mem_filter.mp hv).2
    have rg := raw.2.2.2.1
    have nd : ¬key.1.val∣v.2 := raw.2.2.2.2
    have u := (ZMod.isUnit_iff_coprime v.2 key.1.val).mpr
      ((prime.coprime_iff_not_dvd.mpr nd).symm)
    have same : pointSlope key.1.val v=key.2 := slopeOfUnit rg u
    simp only [boundary,ZMod.natCast_zmod_val,same]
  · simp only [boundary,root,false_and,if_false]

private theorem rankedParity {k N n Q r e p : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (key : Key k N)
    (prime : p.Prime) (above : 2^lower k N<p) (good : ¬(p:ℤ)∣fieldBad) (s : ZMod p)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (known : ∀ state q t bits W,2^lower k N<q→(child state q t bits).2=.row W→
      word W p s=if q=p ∧ (t.val:ZMod p)=s then 1 else 0)
    (bits : Tape (LocalBlock k N e Q r key.1.val key.2 GR GA C) (rawCount k N e)) (state : H) (W : Word)
    (returned : (LateInternalRanked.run k e key.1.val key.2 R fieldBad child bits state).2=.row W) : word W p s=boundary key p s := by
  unfold LateInternalRanked.run LateInternalTrialBridge.run at returned
  rw [countedEq] at returned
  obtain ⟨h,u,_,fired⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ returned
  obtain ⟨v,rank,_,keep⟩ := MainReturnedWord.reachedRow _ _ _ _ h u W fired
  have onDomain : v∈domain k N e Q r key.1.val key.2 := FifthPrintedGateWiring.decodedInDomain rank
  let a := key.1.val
  let Y := 2^cut k N e
  let rat := (R.rational e a h v u.2.1).report (y N)
  let alg := (R.algebraic e a h v u.2.1 u.2.2.1).report Y
  let down := fun h q c=>child h q (pointSlope q v) c
  let qs := ordered (2^lower k N) fieldBad alg.factors
  let start := R.enter e a h v u.2.1 u.2.2.1
  let ended := MainInternalChildLoop.run down (childrenRoom N) qs u.2.2.2 start
  change commit N a v rat alg ended.2=.row W at keep
  cases done : ended.2 with
  | failed => simp only [done,commit] at keep; cases keep
  | factor d hd => simp only [done,commit] at keep; cases keep
  | row words =>
    have line : (⟨a,v,rat.factors,(a,1)::alg.factors⟩::words.flatten : Word)=W := by
      apply Outcome.row.inj
      simpa only [done,commit] using keep
    have children := MainReturnedWord.childRows down (childrenRoom N) qs u.2.2.2 start words done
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

theorem internalParity {k N n Q r p : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (prime : p.Prime) (above : 2^lower k N<p) (good : ¬(p:ℤ)∣fieldBad) (s : ZMod p) :
    ∀ fuel j (key : Key k N) (bits : FamilyTape k N Q r GR GA fuel j) (state : H) (W : Word),
    (LateInternalRecursiveMachine.run R fieldBad fuel j key bits state).2=.row W → word W p s=boundary key p s := by
  intro fuel
  induction fuel with
  | zero =>
    intro j key bits state W returned
    simp only [LateInternalRecursiveMachine.run] at returned <;> cases returned
  | succ fuel ih =>
    intro j key bits state W returned
    let e:=levelBits k N (j+1)
    by_cases cap : key.1.val≤2^e
    swap
    · simp only [LateInternalRecursiveMachine.run,e,if_neg cap] at returned <;> cases returned
    by_cases carry : key.1.val≤2^cut k N e
    · exact ih (j+1) key (bits key).1 state W (by
        simpa only [LateInternalRecursiveMachine.run,e,if_pos cap,if_pos carry] using returned)
    · let down := fun (h : H) (q : ℕ) (t : ZMod q) (v : FamilyTape k N Q r GR GA fuel (j+1))=>
        if hq : legal k N q then LateInternalRecursiveMachine.run R fieldBad fuel (j+1) (keyAt hq t) v h
        else (h,.failed)
      have checked : (LateInternalRanked.run k e key.1.val key.2 R fieldBad down (bits key).2 state).2=.row W := by
        simpa only [LateInternalRecursiveMachine.run,e,if_pos cap,if_neg carry,down] using returned
      apply rankedParity R fieldBad key prime above good s down _ (bits key).2 state W checked
      intro h q t v Ws _aq row
      by_cases hq : legal k N q
      · have rd : (LateInternalRecursiveMachine.run R fieldBad fuel (j+1) (keyAt hq t) v h).2=.row Ws := by
          simpa only [down,dif_pos hq] using row
        exact ih (j+1) (keyAt hq t) v h Ws rd
      · simp only [down,dif_neg hq] at row <;> cases row

theorem launchParity {k N n Q r p : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ)
    (prime : p.Prime) (above : 2^lower k N<p) (good : ¬(p:ℤ)∣fieldBad) (s : ZMod p)
    (fuel j : ℕ) (q : Incoming k N) (t : ZMod q.val)
    (bits : FamilyTape k N Q r GR GA fuel j) (h : H) (W : Word)
    (returned : (LateInternalRecursiveMachine.launch R fieldBad fuel j q.val t bits h).2=.row W) :
    word W p s=if q.val=p ∧ (t.val:ZMod p)=s then 1 else 0 := by
  rw [LateInternalAtPhysicalRoot.launchEq] at returned
  exact internalParity R fieldBad prime above good s fuel j ⟨q,t⟩ bits h W returned

end LateInternalIdealParity
set_option linter.hashCommand false in
#print axioms LateInternalIdealParity.launchParity
