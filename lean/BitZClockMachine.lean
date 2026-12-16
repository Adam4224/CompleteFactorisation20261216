module

public import BitZClockPair

@[expose] public section

/-! The whole deterministic generator, from arbitrary scratch RAM through
the two output buffers and erasure of all used slots. -/
namespace BitZClock
open BitXCode BitXHeap BitXHeap.Tree
open BitYBatch (program oldPc)
local infixr:65 " ;; " => Traffic.seq
set_option maxHeartbeats 2600000

structure Result where
  words : Word × Word
  top : Word
  mem : RAM
  log : Traffic

def generate (p : T) (w N j f : ℕ) (m : RAM) : Result :=
  let a := untilExit p w (encode w f) (init w (program p) N j m)
  let b := readPair w a.1.mem (a.1.ptr 4)
  let z := clear w a.1.top a.1.mem
  ⟨b.1,a.1.top,z.1,mount 32 w N.size j.size ;; a.2 ;; b.2 ;; z.2⟩

def price (w b j f : ℕ) :=
  (32+w+1)*(8*sweepMax 32 w)+(b+j+1)*clearMax 32 w+
  (f+1)*stepMax 32 w+(w+3)*stepMax 32 w+(b+j+f+1)*clearMax 32 w

structure Generated (w N j f x y : ℕ) (a : Result) : Prop where
  words : a.words = (encode x.size x,encode y.size y)
  draws : a.log.draws = 0
  erase : ∃ t ≤ N.size+j.size+f, a.top = encode w t ∧
    ∀ q ≤ t, ∀ i ∈ keys w (encode w q), a.mem i = false
  charge : a.log.price 32 w ≤ price w N.size j.size f

theorem correct {p : T} {N j f w x y : ℕ}
    {t : State 32 (BitYBatch.labels p)}
    (run : BitYBatch.BoundedSteps (program p) f (start (program p) N j) t)
    (label : t.pc = oldPc p 36) (result : Rep t.mem t.top (.pair (num x) (num y)) (t.ptr 4))
    (wide : N.size+j.size+f ≤ w) (fit : x.size+y.size ≤ w) (m : RAM) :
    Generated w N j f x y (generate p w N j f m) := by
  let a := untilExit p w (encode w f) (init w (program p) N j m)
  let b := readPair w a.1.mem (a.1.ptr 4)
  let z := clear w a.1.top a.1.mem
  obtain ⟨i,le,path⟩ := run
  have room : N.size+j.size+f < 2^w := wide.trans_lt Nat.lt_two_pow_self
  obtain ⟨v,top⟩ := start_valid (program p) N j
  obtain ⟨sim,_,space,draws,steps⟩ := prefix_sim path label
    (start_sim (program p) N j m (w:=w) (by omega)) v (f:=f) (by rw [top]; exact room) (by omega) le
  rw [top] at space
  have cap : t.top < 2^w := by omega
  have pt : a.1.ptr 4 = encode w (t.ptr 4) := by unfold a; rw [sim.2]; rfl
  have sz : a.1.top = encode w t.top := by unfold a; rw [sim.2]; rfl
  have read : b = readPair w a.1.mem (encode w (t.ptr 4)) := by unfold b; rw [pt]
  have erased : z = clear w (encode w t.top) a.1.mem := by unfold z; rw [sz]
  change Sim w t a.1 at sim
  have data := readPair_eq result sim.1 cap fit
  rw [← read] at data
  obtain ⟨out,quiet,copyFee⟩ := data
  have clean := clear_account 32 cap a.1.mem
  rw [← erased] at clean
  change Generated w N j f x y
    ⟨b.1,a.1.top,z.1,mount 32 w N.size j.size ;; a.2 ;; b.2 ;; z.2⟩
  change a.2.draws = 0 at draws
  refine ⟨out,?_,⟨t.top,by omega,sz,?_⟩,?_⟩
  · simp only [Traffic.draws,mount_draws,draws,quiet,clean.1,Nat.add_zero]
  · intro q hq l hl
    change z.1 l = false
    rw [erased]
    exact clear_inside cap _ hq hl
  · have initFee := mount_le 32 w N.size j.size
    have stepFee : a.2.price 32 w ≤ (f+1)*stepMax 32 w :=
      steps.trans (Nat.mul_le_mul_right _ (by omega))
    have clearFee : z.2.price 32 w ≤ (N.size+j.size+f+1)*clearMax 32 w :=
      clean.2.trans (Nat.mul_le_mul_right _ (by omega))
    simp only [Traffic.price,price]
    omega

end BitZClock

set_option linter.hashCommand false in
#print axioms BitZClock.correct
