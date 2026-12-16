module

public import BitYBatchBoot
public import BitYBatchGather
public import BitYBatchOutput

@[expose] public section

/-! The fixed batched heap machine consumes the prescribed number of fair
bits, evaluates its mounted code once, and emits a validated factor. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCode BitXCursor.Heap
open BitXStop (Path coins)

def bound (p : T) (N k B n : ℕ) : ℕ :=
  (mountOps p).length + 93*n + 200*(N.size+k.size+B.size+1)*(B+1)

theorem finish_steps {p : T} {N k base d n : ℕ} {w : Word} {s : State 32 (labels p)}
    (entry : s.pc = oldPc p 28) (ready : Ready p N k base w s)
    (eval : Counted p (inputCode N k w) (outputCode (some (some d))) n) (safe : Safe N d) :
    Priced p s [] d (93*n+13*d.size+21) := by
  obtain ⟨args,prepare,atCore,stack,code,value,argsReady⟩ := prepare_steps entry ready
  obtain ⟨done,cost,le,run,atDone,_,hit,st⟩ := BitXHeap.Tree.eval_counted (program_core p) eval
    atCore stack code value argsReady.nullMem
  have nil : done.ptr noneReg = 0 := (st.ptr _ (Or.inr (by decide))).trans argsReady.null
  have input : done.input = encode N.size N := st.input.trans argsReady.input
  have out : done.out = Output.blank N.size := st.out.trans argsReady.out
  let result := {done with pc := oldPc p 37}
  have branch : BoundedSteps (program p) 1 done result :=
    BoundedSteps.equal_no atDone (dispatch_code p) (by rw [nil]; exact hit.pos.ne')
  obtain ⟨last,emit,halt⟩ := parse_counted (p := p) (P := program p) (liftPc p) (output_code p)
    (s := result) rfl nil input out hit safe
  have stop : Priced p last [] d 0 := ⟨[],.halt halt,rfl,le_rfl⟩
  have compute : BoundedSteps (program p) (93*n+6) args done := ⟨cost,le,run⟩
  exact (Priced.prepend (prepare.trans (compute.trans (branch.trans (BoundedSteps.ofSteps emit)))) stop).weaken
    (by omega)

theorem successful_path {p : T} {N k B d n : ℕ} {w : Word}
    (length : w.length = B)
    (eval : Counted p (inputCode N k w) (outputCode (some (some d))) n) (safe : Safe N d) :
    ∃ tr, Path (step (program p)) (BitXHeap.start (program p) N (pack k B)) tr (some d) ∧
      coins tr = w ∧ tr.length ≤ bound p N k B n := by
  obtain ⟨t,base,boot,entry,ready,bits⟩ := boot_steps p N k B
  have count : value (encode B.size B) = w.length := by
    rw [length,value_encode (Nat.lt_size_self B)]
  have finish (u : State 32 (labels p)) (pc : u.pc = oldPc p 28) (h : Ready p N k base ([]++w) u) :
      Priced p u [] d (93*n+13*d.size+21) := finish_steps pc (by simpa only [List.nil_append] using h) eval safe
  have before := Priced.prepend boot (gather entry ready bits count finish)
  simp only [encode_length,length] at before
  have width := Nat.size_le_size safe.2.1.le
  let L := N.size+k.size+B.size+1
  have small : 9*N.size+11*k.size+15+13*d.size+21 ≤ 60*L := by dsimp only [L]; omega
  have many : (12*(B.size+1)+7)*(B+1) ≤ (20*L)*(B+1) := by
    apply Nat.mul_le_mul_right
    dsimp only [L]
    omega
  have fixed : 60*L ≤ (60*L)*(B+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply before.weaken
  change _ ≤ (mountOps p).length + 93*n + (200*L)*(B+1)
  have sum : (60*L)*(B+1) + (20*L)*(B+1) ≤ (200*L)*(B+1) := by
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  omega

end BitYBatch

set_option linter.hashCommand false in
#print axioms BitYBatch.successful_path
