module

public import BitTapeOrderAnswerControl

@[expose] public section

/-! Four static evaluator sites and the final modular products. -/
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

inductive Site where
  | test | derivative | den | root

def src : Site → Slot
  | .test => 6
  | .derivative => 9
  | .den => 4
  | .root => 15

def dst : Site → Slot
  | .test => 7
  | .derivative => 10
  | .den => 11
  | .root => 16

def link (a : Site) : Link Slot Slot where
  toSlot i := match i.val with
    | 0 => some 0
    | 1 => some 1
    | 2 => some (src a)
    | 3 => some (dst a)
    | _ => none
  fromSlot i :=
    if i=0 then some 0 else if i=1 then some 1 else if i=src a then some 2
    else if i=dst a then some 3 else none
  forward := by
    intro i j h;fin_cases i <;> cases h <;> cases a <;> rfl
  backward := by
    intro i j h;split_ifs at h <;> cases h <;> subst i <;> rfl

def evaluate (a : Site) := (link a).subcall Evaluate.block

theorem eval_exec (A : ℕ) (m : ZMod N) (p : Word) (a : Site) (s : Mem)
    (e : s 0=nat N := by rfl) (f : s 1=enc m := by rfl)
    (g : s (src a)=word p := by rfl) (d : s (dst a)=[] := by rfl) :
    (evaluate a).Exec s (put s (dst a) (enc (evaluateRun A m p).1)) (200*(evaluateRun A m p).2) := by
  apply (link a).subrun (Evaluate.exec A m p)
  · intro i
    fin_cases i
    · exact e.symm
    · exact f.symm
    · exact g.symm
    · exact d.symm
    all_goals rfl
  · intro i
    fin_cases i
    · cases a <;> exact e.symm
    · cases a <;> exact f.symm
    · cases a <;> exact g.symm
    · cases a <;> rfl
    all_goals rfl
  · intro i h
    have ne : i ≠ dst a := by
      intro b;subst i;cases a <;> cases h
    simp [put,ne]

def post (i j k t : Slot) := (call Mul.block i j k).seq (call Rem.block k 0 t)

theorem mod_exec (x y : ZMod N) (i j k t : Slot) (s : Mem)
    (h : Lift.Apart i j k := by decide) (g : Lift.Apart k 0 t := by decide)
    (hn : s 0=nat N := by rfl) (hx : s i=enc x := by rfl) (hy : s j=enc y := by rfl)
    (hk : s k=[] := by rfl) (ht : s t=[] := by rfl) :
    (post i j k t).Exec s (put (put s k (nat (x.val*y.val))) t (enc (x*y)))
      (6000*(N.size+1)^2) := by
  have run := Height.times x.val y.val N.size
    (Nat.size_le_size (ZMod.val_lt x).le) (Nat.size_le_size (ZMod.val_lt y).le)
  have r₁ := store run i j k s h hx hy hk
  have pos : 0<(N:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have red := Rem.exec (a:=Evaluate.sum x y 0) pos
  have fee := Evaluate.rem_cost 0 x y 0
  rw [Evaluate.residue,Int.natAbs_natCast] at red
  have sm : Evaluate.sum x y 0 = ((x.val*y.val:ℕ):ℤ) := by simp [Evaluate.sum]
  rw [sm,Int.cast_zero,zero_add] at red
  rw [sm] at fee
  have r₂ := store red k 0 t (put s k (nat (x.val*y.val))) g (by simp only [put,if_true];rfl)
    (by simp only [put,if_neg g.1.symm,hn];rfl) (by simp [put,g.2.1.symm,ht])
  apply (r₁.seq r₂).mono
  simp only [divideTicks,width,Int.natAbs_natCast,Int.natAbs_zero,Nat.size_zero] at fee
  unfold Height.square
  simp only [Int.natAbs_natCast]
  ring_nf at fee ⊢
  omega

end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.mod_exec
