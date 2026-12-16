module

public import BitYClock
public import BitYBatchRun

@[expose] public section

/-! A deterministic prefix of a fixed heap program returns both clock
parameters in register 4. A zero batch disables all fair input here. -/
namespace BitZClock
open BitXCode BitXHeap BitXHeap.Tree BitYCost BitYFeasible
open BitXCursor.Heap (inputCode mountOps)
open BitYParameters (Query input width params)
open BitYBatch (BoundedSteps program oldPc pack)
set_option maxHeartbeats 2200000

theorem compiled :
    ∃ (p : T) (d : ℕ), ∀ (N k : ℕ), 0 < N →
      Within p (inputCode N k []) (params N k) ((N.size+k+2)^d) := by
  obtain ⟨q,c,small,run⟩ := BitYParameters.packed_index.fast.pair BitYParameters.timeout.fast
  obtain ⟨d,hd⟩ := (((Small.const 1).add (.const 6)).add small).add (.const 1)
  refine ⟨.app (.lam q) (.mk .arg (.fst .self)),d,fun N k pos => ?_⟩
  let s : Query := ⟨N,k,pos⟩
  have arg : Within (.mk .arg (.fst .self)) (inputCode N k []) (input s) 6 :=
    .mk .arg Within.self.left
  exact (Within.app .lam arg (run s (.pair q (inputCode N k [])))).mono (hd s)

def budget (p : T) (d N k : ℕ) :=
  (mountOps p).length+9*N.size+11*k.size+15 + 12 + 8 + (93*(N.size+k+2)^d+6)

theorem steps :
    ∃ (p : T) (d : ℕ), ∀ (N k : ℕ), 0 < N →
      ∃ t, BoundedSteps (program p) (budget p d N k)
        (start (program p) N (pack k 0)) t ∧ t.pc = oldPc p 36 ∧
        Rep t.mem t.top (params N k) (t.ptr 4) := by
  obtain ⟨p,d,h⟩ := compiled
  refine ⟨p,d,fun N k pos => ?_⟩
  obtain ⟨i,le,ev⟩ := h N k pos
  obtain ⟨a,base,boot,entry,ready,bits⟩ := BitYBatch.boot_steps p N k 0
  obtain ⟨b,work,kept,halt|draw⟩ := BitYBatch.counter_steps entry ready bits
  · obtain ⟨args,prepare,atCore,stack,code,value,argsReady⟩ := BitYBatch.prepare_steps halt.2 kept
    obtain ⟨done,cost,paid,run,atDone,_,hit,_⟩ := eval_counted (BitYBatch.program_core p) ev
      atCore stack code value argsReady.nullMem
    have core : BoundedSteps (program p) (93*(N.size+k+2)^d+6) args done :=
      ⟨cost,by omega,run⟩
    have zero : BoundedSteps (program p) 12 a b := by simpa using work
    exact ⟨done,((boot.trans zero).trans prepare).trans core,atDone,hit⟩
  · obtain ⟨after,hpos,_⟩ := draw
    rw [value_encode (Nat.lt_size_self _)] at hpos
    omega

end BitZClock

set_option linter.hashCommand false in
#print axioms BitZClock.steps
