module

public import BitTapeRecord
public import BitTapeCompile
public import BitXHeapWord
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Binary countdown. Decrement flips a run of trailing zeros. On
unwind the inverse increment flips exactly the same number of ones.
A zero digit pays for the work of borrowing across it. -/
namespace BitTape.Countdown
open BitXHeap (Word encode)
def code (n : ℕ) := encode n.size n

theorem half_size {n : ℕ} (h : 0<n) : n.size = (n/2).size+1 := by
  by_cases b : n%2=1
  · have eq : Nat.bit true (n/2) = n := by rw [Nat.bit_true]; dsimp; omega
    exact (congrArg Nat.size eq).symm.trans (Nat.size_bit (b:=true) (n:=n/2) (by rw [eq];omega))
  · have eq : Nat.bit false (n/2) = n := by rw [Nat.bit_false]; dsimp; omega
    exact (congrArg Nat.size eq).symm.trans (Nat.size_bit (b:=false) (n:=n/2) (by rw [eq];omega))

theorem code_pos {n : ℕ} (h : 0<n) :
    code n = decide (n%2=1) :: code (n/2) := by
  rw [code,half_size h,encode]
  rfl

@[simp] theorem code_length (n : ℕ) : (code n).length=n.size := BitXHeap.encode_length _ _

inductive Step : Word → Word → Prop
  | last : Step [true] []
  | odd (b : Bool) (bs : Word) : Step (true::b::bs) (false::b::bs)
  | borrow {x y : Word} (h : Step x y) : Step (false::x) (true::y)

theorem step (n : ℕ) : Step (code (n+1)) (code n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · subst n;exact Step.last
    rw [code_pos (show 0<n+1 by omega),code_pos (show 0<n by omega)]
    by_cases h : n%2=1
    · rw [decide_eq_true h,decide_eq_false (show ¬(n+1)%2=1 by omega),
        show (n+1)/2=n/2+1 by omega]
      exact .borrow (ih _ (by omega))
    · rw [decide_eq_false h,decide_eq_true (show (n+1)%2=1 by omega),
        show (n+1)/2=n/2 by omega,code_pos (show 0<n/2 by omega)]
      exact .odd _ _

def borrow : Word → ℕ
  | false::bs => borrow bs+1
  | _ => 0

theorem potential {x y : Word} (h : Step x y) :
    borrow x + y.count false ≤ x.count false + 1 := by
  induction h with
  | last => decide
  | odd b bs => simp [borrow]
  | borrow h ih =>
    simp only [borrow,List.count_cons,beq_self_eq_true,ite_true] at *
    simp
    omega

def period (n : ℕ) := 4*borrow (code n)+9
def work : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,n => work t (n+1)+period (n+1)

theorem work_potential (t n : ℕ) :
    work t n + 4*(code n).count false ≤ 13*t+4*(code (t+n)).count false := by
  induction t generalizing n with
  | zero => simp [work]
  | succ t ih =>
    rw [work,period,show t+1+n=t+(n+1) by omega]
    have h := potential (step n)
    have a := ih (n+1)
    omega

theorem work_le (t n : ℕ) : work t n ≤ 13*t+4*(t+n).size := by
  have h := work_potential t n
  have l := List.count_le_length (a:=false) (l:=code (t+n))
  rw [code_length] at l
  omega

end BitTape.Countdown
#print axioms BitTape.Countdown.work_le
#print axioms BitTape.Countdown.step
