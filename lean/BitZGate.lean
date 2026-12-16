module

public import BitZClockUniform

@[expose] public section

/-! The recursive program can use one deterministic subroutine for
both node tests and exact division. On entry to a node use divisor zero,
ignoring that quotient. On a split use the verified divisor. -/
namespace BitZGate
open BitXCode BitXHeap BitXHeap.Tree
open BitYArithmetic (primeCode primePrice prime_counted divCost div_counted)
open BitYCost (Within)
open BitYBatch (BoundedSteps program oldPc pack)
open BitXCursor.Heap (inputCode mountOps)
set_option maxHeartbeats 2400000

def code : T :=
  .mk (.branch (.app primeCode .arg) (.literal (num 0)) (.literal (num 1)))
    (.app (.app divCode .arg) (.fst .self))

def visits (N k : ℕ) := (2+primePrice N.size+1+1)+(2+3+divCost N k+31)+1

theorem counted (N k : ℕ) :
    Within code (inputCode N k [])
      (.pair (num (NativeLiteralPrimeTest.test N).toNat) (num (N/k))) (visits N k) := by
  have a : Counted .arg (inputCode N k []) (num N) 2 := .fst .env
  have b : Counted (.fst .self) (inputCode N k []) (num k) 3 := .fst (.snd .env)
  have prime : Within (.app primeCode .arg) (inputCode N k [])
      (.bit (NativeLiteralPrimeTest.test N)) (2+primePrice N.size) := prime_counted a
  apply Within.mk _ (div_counted a b)
  cases e : NativeLiteralPrimeTest.test N <;> rw [e] at prime
  · exact prime.no .literal
  · exact prime.yes .literal

def fuel (p : T) (N k n : ℕ) :=
  (mountOps p).length+9*N.size+11*k.size+15 + 12 + 8 + (93*n+6)

theorem lift {p z : T} {N k n : ℕ} (h : Within p (inputCode N k []) z n) :
    ∃ t, BoundedSteps (program p) (fuel p N k n)
        (start (program p) N (pack k 0)) t ∧ t.pc = oldPc p 36 ∧
        Rep t.mem t.top z (t.ptr 4) := by
  obtain ⟨i,le,ev⟩ := h
  obtain ⟨a,base,boot,entry,ready,bits⟩ := BitYBatch.boot_steps p N k 0
  obtain ⟨b,work,kept,halt|draw⟩ := BitYBatch.counter_steps entry ready bits
  · obtain ⟨args,prepare,atCore,stack,code,value,argsReady⟩ := BitYBatch.prepare_steps halt.2 kept
    obtain ⟨done,cost,paid,run,atDone,_,hit,_⟩ := eval_counted (BitYBatch.program_core p) ev
      atCore stack code value argsReady.nullMem
    have core : BoundedSteps (program p) (93*n+6) args done :=
      ⟨cost,by omega,run⟩
    have zero : BoundedSteps (program p) 12 a b := by simpa using work
    exact ⟨done,((boot.trans zero).trans prepare).trans core,atDone,hit⟩
  · obtain ⟨after,hpos,_⟩ := draw
    rw [value_encode (Nat.lt_size_self _)] at hpos
    omega


end BitZGate
