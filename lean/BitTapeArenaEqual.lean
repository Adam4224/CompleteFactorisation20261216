module

public import BitTapeArenaFresh

@[expose] public section

namespace BitTape.Arena
variable {r l N : ℕ}
namespace Equal
open Memory (setup)

def rule : Rule Memory.Stack Cell (Option Bool)
  | none,_ => (none,Memory.idle)
  | some b,v =>
    match v .src,v .addr with
    | none,none => (none, Memory.bank .stay .stay (putBit b) .stay)
    | some _,some _ => (some b,Memory.bank .pop .pop .stay .stay)
    | _,_ => (some false,Memory.bank .pop .pop .stay .stay)

theorem stopped : Stopped rule none := fun _ => rfl
abbrev Run := Runs rule

theorem done (b : Bool) : Run (some b) (setup [] [] []) none (setup [] [] (tally b.toNat)) 1 := by
  cases b <;> exact Runs.one rfl (by intro i; cases i <;> rfl)

theorem left (b : Bool) (n : ℕ) :
    Run (some b) (setup (tally (n+1)) [] []) none (setup [] [] []) (n+2) := by
  induction n generalizing b with
  | zero =>
    have h : Run (some b) (setup (tally 1) [] []) (some false) (setup [] [] []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact h.trans (done false)
  | succ n ih =>
    have h : Run (some b) (setup (tally (n+2)) [] []) (some false) (setup (tally (n+1)) [] []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact (h.trans (ih false)).mono (by omega)

theorem right (b : Bool) (n : ℕ) :
    Run (some b) (setup [] (tally (n+1)) []) none (setup [] [] []) (n+2) := by
  induction n generalizing b with
  | zero =>
    have h : Run (some b) (setup [] (tally 1) []) (some false) (setup [] [] []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact h.trans (done false)
  | succ n ih =>
    have h : Run (some b) (setup [] (tally (n+2)) []) (some false) (setup [] (tally (n+1)) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact (h.trans (ih false)).mono (by omega)

theorem run (a b : ℕ) :
    Run (some true) (setup (tally a) (tally b) []) none
      (setup [] [] (tally (decide (a=b)).toNat)) (a+b+1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact done true
    | succ b => simp; exact right true b
  | succ a ih =>
    cases b with
    | zero => simp; exact left true a
    | succ b =>
      have h : Run (some true) (setup (tally (a+1)) (tally (b+1)) [])
          (some true) (setup (tally a) (tally b) []) 1 :=
        .one rfl (by intro i; cases i <;> rfl)
      simp only [Nat.succ.injEq]
      exact (h.trans (ih b)).mono (by omega)

def port : Link Memory.Stack (Stack r) where
  toSlot
    | .src => some (.addr)
    | .addr => some (.data)
    | .data => some (.flag)
    | _ => none
  fromSlot
    | .addr => some (.src)
    | .data => some (.addr)
    | .flag => some (.data)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def compare (i j : Fin r) : Block (Stack r) :=
  ((Block.copy (.ptr i) .addr (by nofun)).seq (Block.copy (.ptr j) .data (by nofun))).seq
    (port.call rule (some true) none stopped)

theorem exec {s : BitXHeap.State r l} (v : BitXHeap.Valid s N) (o : List Bool) (i j : Fin r) :
    (compare i j).Exec (bank s o) (changeAt (bank s o) .flag
      (tally (decide (s.ptr i=s.ptr j)).toNat)) (price s.top) := by
  have a := duplicate (i:=.ptr i) (j:=.addr) (m:=bank s o) (x:=tally (s.ptr i)) (by nofun) rfl rfl
  have b := duplicate (i:=.ptr j) (j:=.data) (m:=changeAt (bank s o) .addr (tally (s.ptr i)))
    (x:=tally (s.ptr j)) (by nofun) rfl rfl
  have c := port.invoke stopped (run (s.ptr i) (s.ptr j))
    (m:=changeAt (changeAt (bank s o) .addr (tally (s.ptr i))) .data (tally (s.ptr j)))
    (s:=changeAt (bank s o) .flag (tally (decide (s.ptr i=s.ptr j)).toNat))
    (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl)
    (by intro k h; cases k <;> first | rfl | cases h)
  apply ((a.seq b).seq c).mono
  simp only [length_tally,price]
  nlinarith [v.ptr i,v.ptr j]

end Equal
end BitTape.Arena
#print axioms BitTape.Arena.Equal.exec
