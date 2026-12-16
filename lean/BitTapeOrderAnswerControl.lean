module

public import BitTapeOrderEvaluate

@[expose] public section

/-! A deterministic one-branch continuation. Register 31 is private
control and must be empty on entry and return. Only the final sweep
clears other temporaries. -/
namespace BitTape.Order.Answer
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock BitPublicLiftClock BitPublicModularClock
open MainInternalChildLoop (Outcome)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put call store tick lit literal tick_run cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
open BitTape.Order.Evaluate (enc)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {N : ℕ} [NeZero N]

def result : Outcome N (ZMod N) → L
  | .row z => enc z
  | .factor d _ => .mark::nat d
  | .failed => []

def Done (P : Block Slot) (m : Mem) (v : L) (n : ℕ) : Prop :=
  ∃ s, P.Exec m s n ∧ s 31=[] ∧ s 5=v ∧ ∀ i : Slot, i.val < 5 → s i=m i

def dispatch (f : View Slot Cell → Bool) : Rule Slot Cell Bool
  | false,v => (true,fun i => if i=31 ∧ f v then .push .mark else .stay)
  | true,_ => (true,fun _ => .stay)
def flag (f : View Slot Cell → Bool) :=
  (Sweep.identity Slot).call (dispatch f) false true (fun _ => rfl)
def branch (f : View Slot Cell → Bool) (P : Block Slot) :=
  (flag f).seq (((tick 31 .pop).seq P).loop 31)

namespace Done
variable {m s : Mem} {v : L} {P Q : Block Slot} {n j k : ℕ}

theorem mono (h : Done P m v n) (le : n≤k) : Done P m v k := by
  obtain ⟨s,h,a⟩ := h
  exact ⟨s,h.mono le,a⟩

theorem seq (h : P.Exec m s j) (a : Done Q s v n)
    (ret : ∀ i : Slot, i.val < 5 → s i=m i) : Done (P.seq Q) m v (j+1+n) := by
  obtain ⟨t,r,b,c,d⟩ := a
  exact ⟨t,h.seq r,b,c,fun i h => (d i h).trans (ret i h)⟩

theorem yes (f : View Slot Cell → Bool) (test : f (peek m)=true)
    (h : Done P m v n) (e : m 31=[]) : Done (branch f P) m v (n+7) := by
  let t := put m 31 [.mark]
  have a : Runs (dispatch f) false m true t 1 := by
    apply Runs.one rfl
    intro i;by_cases q : i=31 <;> simp [t,put,dispatch,q,e,test,Cmd.act]
  have g := (Sweep.identity Slot).invoke (m:=m) (s:=t) (fun _ => rfl) a
    (fun _ => rfl) (fun _ => rfl) (by intro i u; cases u)
  have b := tick_run 31 t .pop [.mark]
  have back : put t 31 (Cmd.pop.act [.mark])=m := by
    funext i;by_cases q : i=31 <;> simp [q,put,t,e,Cmd.act]
  rw [back] at b
  obtain ⟨s,r,off,rest⟩ := h
  have ne : t 31≠[] := by intro u;cases u
  have c := (b.seq r).iter ne (Block.exit _ off)
  exact ⟨s,(g.seq c).mono (by omega),off,rest⟩

theorem no (f : View Slot Cell → Bool) (test : f (peek m)=false)
    (P : Block Slot) (e : m 31=[]) (o : m 5=v) : Done (branch f P) m v 3 := by
  have a : Runs (dispatch f) false m true m 1 := by
    apply Runs.one rfl
    intro i;simp [dispatch,test,Cmd.act]
  have g := (Sweep.identity Slot).invoke (m:=m) (s:=m) (fun _ => rfl) a
    (fun _ => rfl) (fun _ => rfl) (by intro i u; cases u)
  exact ⟨m,g.seq (Block.exit _ e),e,o,fun _ _ => rfl⟩

end Done

def input (l p v : Word) (m : ZMod N) :=
  put (put (put (put (put (fun _ => []) 0 (nat N)) 1 (enc m))
    2 (word l)) 3 (word p)) 4 (word v)

def active (i : Slot) (v : View Slot Cell) := (v i).isSome
def unit (v : View Slot Cell) : Bool := match v 5 with
  | some (.bit _) => true
  | _ => false

end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.Done.yes
