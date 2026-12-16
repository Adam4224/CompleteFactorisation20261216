module

public import LateInternalPhysicalMachine
public import NativeReturnedBox
public import MainExecutedRationalGate
import all LateInternalTrialBridge

@[expose] public section

/-! Astra 6.2. All coordinates recorded by the cached native internal
search fit the single probe-access envelope. This holds for every
returned tape and uses the actual rounded box at each level. -/
noncomputable section
namespace LateInternalReturnedCoordinates

open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry NativeLateMainIncoming
open FifthPrintedStoppedSource (Point)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word commit)
open MainInternalRecursiveExecution (Recognizers)
open LateInternalRanked (domain LocalBlock)
open LateInternalStopped (childrenRoom rawCount)
open LateInternalRecursiveMachine (Key FamilyTape legal)
open NativeReturnedBox (Within)
open private countedEq from LateInternalTrialBridge
open LateInternalRecursiveMachine (keyAt)
open scoped Classical
set_option maxRecDepth 28000
set_option maxHeartbeats 12500000
universe u

abbrev envelope (N : ℕ) := (2:ℕ)^(2*N.size)

private theorem ranked {k N n Q r e p V : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (s : ZMod p)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (known : ∀h q t bits W,(child h q t bits).2=.row W → Within V W)
    (fit : width k N e≤V)
    (bits : Tape (LocalBlock k N e Q r p s GR GA C) (rawCount k N e)) (h : H) (W : Word)
    (returned : (LateInternalRanked.run k e p s R fieldBad child bits h).2=.row W) : Within V W := by
  unfold LateInternalRanked.run LateInternalTrialBridge.run at returned
  rw [countedEq] at returned
  obtain ⟨z,u,_,fired⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ returned
  obtain ⟨v,rank,_,keep⟩ := MainReturnedWord.reachedRow _ _ _ _ z u W fired
  have onBox : v∈domain k N e Q r p s := FifthPrintedGateWiring.decodedInDomain rank
  have vFit := NativeReturnedBox.raw_box onBox
  let Y := 2^cut k N e
  let rr := (R.rational e p z v u.2.1).report (y N)
  let ar := (R.algebraic e p z v u.2.1 u.2.2.1).report Y
  let down := fun a q bits=>child a q ((v.1:ZMod q)*(v.2:ZMod q)⁻¹) bits
  let qs := ordered (2^lower k N) fieldBad ar.factors
  let start := R.enter e p z v u.2.1 u.2.2.1
  let ended := MainInternalChildLoop.run down (childrenRoom N) qs u.2.2.2 start
  change commit N p v rr ar ended.2=.row W at keep
  cases done : ended.2 with
  | failed => simp only [done,commit] at keep; cases keep
  | factor d hd => simp only [done,commit] at keep; cases keep
  | row words =>
    have exactWord : (⟨p,v,rr.factors,(p,1)::ar.factors⟩::words.flatten : Word)=W := by
      apply Outcome.row.inj
      simpa only [done,commit] using keep
    have tail := NativeReturnedBox.child_bound V down (fun h' q b w r=>known h' q _ b w r)
      (childrenRoom N) qs u.2.2.2 start words done
    intro a ha
    rw [←exactWord] at ha
    rcases List.mem_cons.mp ha with front|back
    · subst a
      exact ⟨vFit.1.trans fit,vFit.2.trans fit⟩
    · exact tail a back

theorem rawWidth {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀j : ℕ,
    width k N (levelBits k N (j+1))≤envelope N := by
  filter_upwards [LateInternalDepths.all late,LateInternalProfile.actual late,eventually_gt_atTop (0:ℕ)]
    with N depth height np
  intro j
  have box : width k N (levelBits k N (j+1))≤3*(M N)/4 := (height _ (depth j)).2.2.2.2.2.2.2
  have tiny : 3*(M N)/4≤M N := by omega
  have right : (2:ℕ)^N.size≤envelope N := Nat.pow_le_pow_right (by decide) (by omega)
  exact box.trans (tiny.trans ((MainExecutedRationalGate.heightLe np).trans ((Nat.lt_size_self _).le.trans right)))

theorem model {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,
    ∀{n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ),
    ∀fuel j (key : Key k N) (bits : FamilyTape k N Q r GR GA fuel j) (h : H) (W : Word),
      (LateInternalRecursiveMachine.run R fieldBad fuel j key bits h).2=.row W → Within (envelope N) W := by
  filter_upwards [rawWidth late] with N widths
  intro n Q r F H GR GA R fieldBad fuel
  induction fuel with
  | zero =>
    intro j key bits h W ret
    simp only [LateInternalRecursiveMachine.run] at ret <;> cases ret
  | succ fuel ih =>
    intro j key bits h W ret
    let e:=levelBits k N (j+1)
    by_cases cap : key.1.val≤2^e
    swap
    · simp only [LateInternalRecursiveMachine.run,e,if_neg cap] at ret <;> cases ret
    by_cases gr : key.1.val≤2^cut k N e
    · exact ih (j+1) key (bits key).1 h W (by
        simpa only [LateInternalRecursiveMachine.run,e,if_pos cap,if_pos gr] using ret)
    · let down := fun (z : H) q (s : ZMod q) (cs : FamilyTape k N Q r GR GA fuel (j+1))=>
        if hq : legal k N q then LateInternalRecursiveMachine.run R fieldBad fuel (j+1) (keyAt hq s) cs z
        else (z,.failed)
      have hit : (LateInternalRanked.run k e key.1.val key.2 R fieldBad down (bits key).2 h).2=.row W := by
        simpa only [LateInternalRecursiveMachine.run,e,if_pos cap,if_neg gr,down] using ret
      refine ranked R fieldBad key.2 down ?_ (widths j) (bits key).2 h W hit
      intro z q t c ws row
      by_cases ok : legal k N q
      · exact ih (j+1) (keyAt ok t) c z ws (by simpa only [down,dif_pos ok] using row)
      · simp only [down,dif_neg ok] at row <;> cases row

theorem launch {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,
    ∀{n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ),
    ∀fuel j q (s : ZMod q) (bits : FamilyTape k N Q r GR GA fuel j) (h : H) (W : Word),
      (LateInternalPhysicalMachine.launch R fieldBad fuel j q s bits h).2=.row W → Within (envelope N) W := by
  filter_upwards [model late] with N within
  intro n Q r F H GR GA R fieldBad fuel j q s bits h W ret
  rw [LateInternalPhysicalMachine.launchMatches] at ret
  by_cases base : q≤2^lower k N
  · simp only [LateInternalRecursiveMachine.launch,if_pos base,Outcome.row.injEq] at ret
    subst W
    simp [Within]
  · by_cases ok : legal k N q
    · exact within R fieldBad fuel j (keyAt ok s) bits h W (by
        simpa only [LateInternalRecursiveMachine.launch,if_neg base,dif_pos ok] using ret)
    · simp only [LateInternalRecursiveMachine.launch,if_neg base,dif_neg ok] at ret; cases ret

end LateInternalReturnedCoordinates
set_option linter.hashCommand false in
#print axioms LateInternalReturnedCoordinates.launch
