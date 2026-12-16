module

public import BitTapeRankCore

@[expose] public section

/-! Push the distinct key if needed. The original row becomes
the next sort key and the dense column rank becomes its payload. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

def saved (f : Bool) (x a : L) := if f then .last::(x.reverse++a) else a

theorem save (x s p c d a : L) (f i : Bool) :
    Runs rule (.save f i) (mem s p c x d a) (.payload i)
      (mem s (x.reverse++p) c [] d (saved f x a)) (x.length+1) := by
  induction x generalizing p a with
  | nil => cases f <;> exact .one rfl (by intro j;cases j <;> rfl)
  | cons b x ih =>
    have t : Runs rule (.save f i) (mem s p c (b::x) d a) (.save f i)
        (mem s (b::p) c x d (if f then b::a else a)) 1 :=
      .one rfl (by intro j;cases j <;> cases f <;> rfl)
    have h := t.trans (ih _ _)
    cases f <;> simpa [saved,Nat.one_add] using h

theorem payload (x : List Bool) (s p c d a : L) (i : Bool) :
    Runs rule (.payload i) (mem (bits x++(.last::s)) p c [] d a) (.rank i)
      (mem s p c [] (.sep::.mark::((bits x).reverse++d)) a) (x.length+2) := by
  induction x generalizing d with
  | nil =>
    have t : Runs rule (.payload i) (mem (.last::s) p c [] d a) (.sep i)
        (mem s p c [] (.mark::d) a) 1 := .one rfl (by intro j;cases j <;> rfl)
    exact t.trans (.one rfl (by intro j;cases j <;> rfl))
  | cons b x ih =>
    have t : Runs rule (.payload i) (mem (bits (b::x)++(.last::s)) p c [] d a) (.payload i)
        (mem (bits x++(.last::s)) p c [] (.bit b::d) a) 1 :=
      .one rfl (by intro j;cases j <;> rfl)
    simpa [bits,Nat.one_add] using t.trans (ih _)

theorem rank (x : List Bool) (s p t d a : L) (i : Bool) :
    Runs rule (.rank i) (mem s p (bits x) t d a) .restore
      (mem s p [] ((bits (bump i x)).reverse++t) (.last::((bits (bump i x)).reverse++d)) a)
      (x.length+1) := by
  induction x generalizing i t d with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b x ih =>
    let v := Cell.bit (b != i)
    have h : Runs rule (.rank i) (mem s p (bits (b::x)) t d a) (.rank (b && i))
        (mem s p (bits x) (v::t) (v::d) a) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [bits,bump,v,Nat.one_add] using h.trans (ih _ _ _)

theorem restore (t s p c d a : L) :
    Runs rule .restore (mem s p c t d a) (.start true)
      (mem s p (t.reverse++c) [] d a) (t.length+1) := by
  induction t generalizing c with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b t ih =>
    have h : Runs rule .restore (mem s p c (b::t) d a) .restore
        (mem s p (b::c) t d a) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [Nat.one_add] using h.trans (ih _)

def stream (w : ℕ) (e : Edge) := incoming w (e.1,low e.2 w)
def label (w k : ℕ) := bits (low k w)++[Cell.last]
def piece (w k i : ℕ) := ready w (k,low i w)
def key (w k : ℕ) := bits (high k w)
def bin (w i : ℕ) := bits (low i w)

theorem emit (w k i n : ℕ) (s d a : L) (f c : Bool) :
    Runs rule (.save f c)
      (mem (bits (low i w)++(.last::s)) [] (bin w n) (key w k).reverse d a)
      (.start true)
      (mem s (key w k) (bin w (n+c.toNat)) []
        ((stream w (i,n+c.toNat)).reverse++d) ((if f then (label w k).reverse else [])++a))
      (4*w+5) := by
  have l := save (key w k).reverse (bits (low i w)++(.last::s)) [] (bin w n) d a f c
  rw [List.reverse_reverse,List.append_nil] at l
  have p := l.trans (payload (low i w) s _ _ _ _ _)
  have q := p.trans (rank (low n w) _ _ _ _ _ _)
  rw [bump_low,List.append_nil] at q
  have h := q.trans (restore _ _ _ _ _ _)
  rw [List.reverse_reverse,List.append_nil] at h
  have ld : (bits (low (n+c.toNat) w)).length=w := by simp [low]
  have lk : (key w k).length=w := by simp [key,high,low]
  simp only [List.length_reverse,ld,lk,show ∀ z, (low z w).length=w from fun z=>digits_length z 0 w] at h
  apply Runs.mono (a:=w+1+(w+2)+(w+1)+(w+1))
  · cases f <;> simpa [stream,incoming,stage,pack,saved,bin,key,label,bits,high,low,digits] using h
  · omega

end BitTape.Rank
#print axioms BitTape.Rank.emit
