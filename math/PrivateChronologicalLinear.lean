module

public import PrivateChronologicalAdaptive

@[expose] public section

/-! Astra 6.2. The physical chronological driver threads the unread
class tape forward and writes absolute slot numbers once per reached
slot. The established finite-index driver is its proof-only reference. -/
namespace PrivateChronologicalLinear
open PrivateChronological PrivateCanonicalProduct
open KalaiAdaptiveTranscript
abbrev Reference := PrivateChronologicalAdaptive.Outcome
set_option maxHeartbeats 4000000

inductive Outcome (N : ℕ) (Payload Result : Type*) where
  | factor (d : ℕ) (tested : List ℕ)
  | exhausted (tested : List ℕ)
  | returned (observations : List (ℕ × ℕ)) (retained : List (ℕ × Payload))
      (publicResult : Result) (privateRows : List (ℕ × Row N))

def absolute {n : ℕ} {α : Type*} (base : ℕ) (item : Fin n × α) : ℕ × α :=
  (base+item.1.val,item.2)

def toAbsolute {N n : ℕ} {Payload Result : Type*} (base : ℕ) :
    Reference N Payload Result n → Outcome N Payload Result
  | .factor d used => .factor d (used.map (fun i=>base+i.val))
  | .exhausted used => .exhausted (used.map (fun i=>base+i.val))
  | .returned pub priv =>
    .returned (pub.observations.map (absolute base))
      (pub.retained.map (absolute base)) pub.result (priv.map (absolute base))

def prepend {N : ℕ} {Payload Result : Type*} (base : ℕ) (keep : ℕ → Option Payload)
    (row : Row N) : Outcome N Payload Result → Outcome N Payload Result
  | .factor d used => .factor d (base::used)
  | .exhausted used => .exhausted (base::used)
  | .returned obs privateIds result priv =>
    .returned ((base,row.endpoint.a)::obs)
      (match keep row.endpoint.a with | none=>privateIds | some x=>(base,x)::privateIds)
      result ((base,row)::priv)

theorem map_shift {n : ℕ} {α : Type*} (b : ℕ) (xs : List (Fin n × α)) :
    (xs.map shift).map (absolute b)=xs.map (absolute (b+1)) := by
  simp only [List.map_map]
  congr 1
  funext x
  apply Prod.ext
  · change b+(x.1.val+1)=b+1+x.1.val
    omega
  · rfl

theorem tested_shift {n : ℕ} (b : ℕ) (xs : List (Fin n)) :
    (xs.map Fin.succ).map (fun i : Fin (n+1)=>b+i.val)=xs.map (fun i=>b+1+i.val) := by
  simp only [List.map_map]
  congr 1
  funext i
  change b+(i.val+1)=b+1+i.val
  omega

theorem toAbsolute_prepend {N n : ℕ} {Payload Result : Type*} (b : ℕ)
    (keep : ℕ → Option Payload) (row : Row N) (o : Reference N Payload Result n) :
    toAbsolute b (PrivateChronologicalAdaptive.prepend keep row o)=
      prepend b keep row (toAbsolute (b+1) o) := by
  cases o with
  | factor d used =>
    simp only [PrivateChronologicalAdaptive.prepend,toAbsolute,prepend,List.map_cons,
      Fin.val_zero,Nat.add_zero,tested_shift]
  | exhausted used =>
    simp only [PrivateChronologicalAdaptive.prepend,toAbsolute,prepend,List.map_cons,
      Fin.val_zero,Nat.add_zero,tested_shift]
  | returned pub priv =>
    simp only [PrivateChronologicalAdaptive.prepend,toAbsolute,prepend,List.map_cons,List.map_append,
      map_shift]
    cases keep row.endpoint.a <;> simp [absolute]

/-- A tape step consumes only the currently reached private block. -/
def continueRun {N : ℕ} {Payload Result State : Type*}
    (draw : State → Option PairCode × State) (I : PairCode) :
    {n : ℕ} → Driver ℕ Payload Result n → ℕ → State → Outcome N Payload Result × State
  | _,.done out,_,s => (.returned [] [] out [],s)
  | _,.next keep next,b,s =>
    let packet := draw s
    match packet.1 with
    | none => (.exhausted [b],packet.2)
    | some T =>
      match step N I T with
      | .factor d => (.factor d [b],packet.2)
      | .accepted row =>
        let tail := continueRun draw I (next row.endpoint.a) (b+1) packet.2
        (prepend b keep row tail.1,tail.2)

def execute {N : ℕ} {Payload Result State : Type*} {n : ℕ}
    (draw : State → Option PairCode × State) (D : Driver ℕ Payload Result n) (s : State) :
    Outcome N Payload Result × State :=
  let packet := draw s
  match packet.1 with
  | none => (.exhausted [],packet.2)
  | some I =>
    match guard N I.a with
    | some d => (.factor d [],packet.2)
    | none => continueRun draw I D 0 packet.2

/-- Reference access to a preassigned slot is used only in the proof. -/
def tapeAt {State : Type*} (draw : State → Option PairCode × State) :
    ℕ → State → Option PairCode
  | 0,s => (draw s).1
  | i+1,s => tapeAt draw i (draw s).2

theorem continue_matches {N n : ℕ} {Payload Result State : Type*}
    (draw : State → Option PairCode × State) (I : PairCode)
    (D : Driver ℕ Payload Result n) (b : ℕ) (s : State) :
    (continueRun (N:=N) draw I D b s).1=
      toAbsolute b (PrivateChronologicalAdaptive.continueRun (N:=N) I D
        (fun i=>tapeAt draw i.val s)) := by
  induction D generalizing b s with
  | done out => rfl
  | @next n keep next ih =>
    cases h : (draw s).1 with
    | none =>
      simp [continueRun,PrivateChronologicalAdaptive.continueRun,tapeAt,h,toAbsolute]
    | some T =>
      cases k : step N I T with
      | factor d =>
        simp [continueRun,PrivateChronologicalAdaptive.continueRun,tapeAt,h,k,toAbsolute]
      | accepted row =>
        simp only [continueRun,PrivateChronologicalAdaptive.continueRun,Fin.val_zero,tapeAt,h,k]
        rw [ih row.endpoint.a (b+1) (draw s).2, toAbsolute_prepend] <;> rfl

theorem execute_matches {N n : ℕ} {Payload Result State : Type*}
    (draw : State → Option PairCode × State) (D : Driver ℕ Payload Result n) (s : State) :
    (execute (N:=N) draw D s).1=toAbsolute 0
      (PrivateChronologicalAdaptive.execute N D (draw s).1 (fun i=>tapeAt draw i.val (draw s).2)) := by
  cases h : (draw s).1 with
  | none => simp [execute,PrivateChronologicalAdaptive.execute,h,toAbsolute]
  | some I =>
    cases g : guard N I.a with
    | some d => simp [execute,PrivateChronologicalAdaptive.execute,h,g,toAbsolute]
    | none =>
      simpa only [execute,PrivateChronologicalAdaptive.execute,h,g] using
        (continue_matches (N:=N) draw I D 0 (draw s).2)

end PrivateChronologicalLinear

set_option linter.hashCommand false in
#print axioms PrivateChronologicalLinear.execute_matches
