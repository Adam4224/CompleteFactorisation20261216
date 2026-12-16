module

public import BitYBatchCounter

@[expose] public section

/-! The wrapper draws an entire word before entering the evaluator. Its
prefix may contain arbitrary deterministic work between fair instructions. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCode BitXCursor.Heap
open BitXStop (Path coins)

def Priced (p : T) (s : State 32 (labels p)) (w : Word) (d fuel : ℕ) : Prop :=
  ∃ tr, Path (step (program p)) s tr (some d) ∧ coins tr = w ∧ tr.length ≤ fuel

theorem Priced.weaken {p : T} {s : State 32 (labels p)} {w : Word} {d m fuel : ℕ}
    (h : Priced p s w d m) (le : m ≤ fuel) : Priced p s w d fuel := by
  obtain ⟨tr,run,draws,cost⟩ := h
  exact ⟨tr,run,draws,cost.trans le⟩

theorem Priced.prepend {p : T} {s t : State 32 (labels p)} {w : Word} {d m n : ℕ}
    (h : BoundedSteps (program p) m s t) (k : Priced p t w d n) : Priced p s w d (m+n) := by
  obtain ⟨i,le,work⟩ := h
  obtain ⟨tr,run,draws,cost⟩ := k
  exact ⟨List.replicate i none ++ tr,prepend_work work run,by simpa using draws,
    by simpa only [List.length_append,List.length_replicate] using Nat.add_le_add le cost⟩

private theorem draw_one {p : T} {s : State 32 (labels p)} {w : Word} {d n : ℕ} (b : Bool)
    (entry : s.pc = oldPc p 56)
    (k : Priced p {s with pc := fairAppendPc p 0, bits := Function.update s.bits bitReg b} w d n) :
    Priced p s (b::w) d (1+n) := by
  let l := {s with pc := fairAppendPc p 0, bits := Function.update s.bits bitReg false}
  let r := {s with pc := fairAppendPc p 0, bits := Function.update s.bits bitReg true}
  have fair : step (program p) s = .fair 0 l r := by rw [step,entry,draw_code]; rfl
  obtain ⟨tr,run,draws,cost⟩ := k
  have next : Path (step (program p)) (if b then r else l) tr (some d) := by cases b <;> exact run
  exact ⟨some b :: tr,.fair b fair next,by simp [coins,← draws],by simp only [List.length_cons]; omega⟩

theorem gather {p : T} {N k base d finishCost : ℕ} {bs rest digits : Word}
    {s : State 32 (labels p)} (entry : s.pc = extraPc p 16) (ready : Ready p N k base bs s)
    (raw : RawWord s.mem s.top (digits ++ [true]) (s.ptr counterRoot)) (count : value digits = rest.length)
    (finish : ∀ t, t.pc = oldPc p 28 → Ready p N k base (bs++rest) t → Priced p t [] d finishCost) :
    Priced p s rest d ((12*(digits.length+1)+7)*(rest.length+1)+finishCost) := by
  induction rest generalizing s bs digits with
  | nil =>
    obtain ⟨t,work,kept,halt|draw⟩ := counter_steps entry ready raw
    · exact (Priced.prepend work (finish t halt.2 (by simpa only [List.append_nil] using kept))).weaken (by simp)
    · obtain ⟨after,positive,_,_,_⟩ := draw
      simp only [List.length_nil,positive] at count
      omega
  | cons b rest ih =>
    obtain ⟨t,work,kept,halt|draw⟩ := counter_steps entry ready raw
    · rw [halt.1,List.length_cons] at count
      omega
    · obtain ⟨after,afterCount,width,atDraw,counter⟩ := draw
      let next := {t with pc := fairAppendPc p 0, bits := Function.update t.bits bitReg b}
      have nextReady : Ready p N k base bs next :=
        ready_grow kept ⟨le_rfl,fun _ _ => rfl⟩ (fun _ _ => rfl) rfl rfl
      obtain ⟨mid,append,atLoop,appended,nextCounter⟩ := append_fair_steps (s := next) rfl nextReady counter
      have appended' : Ready p N k base (bs++[b]) mid := by simpa only [next,Function.update_self] using appended
      have remaining : value after = rest.length := by simp only [List.length_cons] at count; omega
      have restFinish (u : State 32 (labels p)) (pc : u.pc = oldPc p 28)
          (h : Ready p N k base ((bs++[b])++rest) u) : Priced p u [] d finishCost :=
        finish u pc (by simpa only [List.append_assoc,List.singleton_append] using h)
      have tail := ih atLoop appended' nextCounter remaining restFinish
      rw [width] at tail
      have run := Priced.prepend work (draw_one b atDraw (Priced.prepend append tail))
      apply run.weaken
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

end BitYBatch
