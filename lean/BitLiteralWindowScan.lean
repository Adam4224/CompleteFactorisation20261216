module

public import Batteries.Tactic.OpenPrivate
public import BitPrivateBandTest
public import BitDirectPrivateSlots
import all BitSeedSelection

@[expose] public section

/-! Astra 6.2. Execute the five ordered decisions and state updates with
integer thresholds on the reached bit string. -/
namespace BitLiteralWindowScan
open MainPrivateScreenScan MainPrivateScreenReports
open BitSeedSelection.IntegerSchedule
open private mainBase_eq from BitSeedSelection
open MainPrivateScreenReports (value_append natPrime)
set_option maxHeartbeats 900000

def base (N : ℕ) (j : Fin 5) := min (2^mainBase N) (2^BitPrivateBandTest.tag N j)

theorem base_eq {N : ℕ} (hN : 0<N) (j : Fin 5) : base N j=baseCutoff N j := by
  simp only [base,baseCutoff,FifthChildSchedule.algebraicBase,cutoff,mainBase_eq hN,BitPrivateBandTest.tag_eq hN]

def withCutoffs {N a : ℕ} (j : Fin 5) (s : State a) (R : Report N j s.remaining)
    (b q : ℕ) (hb : b=baseCutoff N j) : State a := by
  let fast := cast (congrArg (fun u=>SmallPart.Tree (SmallPart.extract u R.base).2) hb.symm) R.fast
  let tree := FastEllipticMergedReport.mergeTree b R.base fast
  let result := SmallPart.extract q tree
  have sound := SmallPart.extractSound q tree
  refine ⟨s.factors++result.1,result.2,?_,?_,extractPositive _ tree⟩
  · intro pe hp
    rcases List.mem_append.mp hp with l|r
    · exact s.valid pe l
    · exact ⟨natPrime (sound.1 pe r).1,(sound.1 pe r).2.2⟩
  · rw [value_append,Nat.mul_assoc,sound.2,s.product]

def update {N a : ℕ} (hN : 0<N) (j : Fin 5) (s : State a) (R : Report N j s.remaining) : State a :=
  withCutoffs j s R (base N j) (2^BitPrivateBandTest.tag N j) (base_eq hN j)

theorem with_eq {N a : ℕ} (j : Fin 5) (s : State a) (R : Report N j s.remaining)
    (b q : ℕ) (hb : b=baseCutoff N j) (hq : q=cutoff N j) :
    withCutoffs j s R b q hb=advance s R := by subst b; subst q; rfl

theorem update_eq {N a : ℕ} (hN : 0<N) (j : Fin 5) (s : State a) (R : Report N j s.remaining) :
    update hN j s R=advance s R :=
  with_eq j s R (base N j) (2^BitPrivateBandTest.tag N j) (base_eq hN j)
    (congrArg (fun e : ℕ=>(2:ℕ)^e) (BitPrivateBandTest.tag_eq hN j))

def finish {N a : ℕ} (hN : 0<N) (caps : Caps) (c : Counts) (s : State a) : ScanResult N a :=
  if h : BitPrivateBandTest.ready N s=true then
    if c.launches<caps.launches then .launch (bumpLaunch c) s ((BitPrivateBandTest.ready_iff hN s).mp h)
    else .stopped .launch
  else .discarded c

theorem finish_eq {N a : ℕ} (hN : 0<N) (caps : Caps) (c : Counts) (s : State a) :
    finish hN caps c s=ReachedFiveScreenScan.finish caps c s := by
  by_cases h : BitPrivateBandTest.ready N s=true
  · simp only [finish,ReachedFiveScreenScan.finish,dif_pos h,dif_pos ((BitPrivateBandTest.ready_iff hN s).mp h)]
  · simp only [finish,ReachedFiveScreenScan.finish,dif_neg h,dif_neg (fun t=>h ((BitPrivateBandTest.ready_iff hN s).mpr t))]

def run {N a : ℕ} (hN : 0<N) (caps : Caps) (gate : BitDirectPrivateSlots.Gates N) :
    List (Fin 5) → Counts → State a → BitDirectPrivateSlots.Input (ScanResult N a)
  | [],c,s,w => some (finish hN caps c s,w)
  | j::js,c,s,w =>
    if c.visits j<caps.visits j then
      (gate j s.remaining s.remaining_pos w).bind fun z=>
        let next := update hN j s z.1
        let used := bumpVisit c j
        if BitPrivateBandTest.passes N j next then run hN caps gate js used next z.2 else some (.discarded used,z.2)
    else some (.stopped (.visit j),w)

theorem run_eq {N a : ℕ} (hN : 0<N) (caps : Caps) (gate : BitDirectPrivateSlots.Gates N)
    (js : List (Fin 5)) (c : Counts) (s : State a) :
    run hN caps gate js c s=BitDirectPrivateSlots.screens caps gate js c s := by
  induction js generalizing c s with
  | nil => funext w; simp only [run,BitDirectPrivateSlots.screens,finish_eq]
  | cons j js ih =>
    funext w
    by_cases room : c.visits j<caps.visits j
    · simp only [run,BitDirectPrivateSlots.screens,if_pos room]
      cases gate j s.remaining s.remaining_pos w with
      | none => rfl
      | some z =>
        obtain ⟨report,tail⟩ := z
        simp only [Option.bind_some]
        rw [update_eq]
        by_cases ok : BitPrivateBandTest.passes N j (advance s report)=true
        · simp only [if_pos ok,if_pos ((BitPrivateBandTest.passes_iff hN _ _).mp ok),ih]
        · simp only [if_neg ok,if_neg (fun t=>ok ((BitPrivateBandTest.passes_iff hN _ _).mpr t))]
    · simp only [run,BitDirectPrivateSlots.screens,if_neg room]

end BitLiteralWindowScan
