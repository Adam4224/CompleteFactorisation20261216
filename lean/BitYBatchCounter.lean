module

public import BitYBatchReady
public import BitYBatchCopy

@[expose] public section

/-! Correctness and an instruction bound for one attempt to decrement. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCode BitXCursor.Heap

theorem borrow_value (n : ℕ) (xs : Word) :
    value (List.replicate n false ++ true :: xs) = value (List.replicate n true ++ false :: xs)+1 := by
  induction n with
  | zero => simp [value]
  | succ n ih => simp only [List.replicate_succ,List.cons_append,value,Bool.toNat_false,Bool.toNat_true]; omega

theorem counter_steps {p : T} {N k base : ℕ} {bs digits : Word} {s : State 32 (labels p)}
    (entry : s.pc = extraPc p 16) (ready : Ready p N k base bs s)
    (raw : RawWord s.mem s.top (digits ++ [true]) (s.ptr counterRoot)) :
    ∃ t, BoundedSteps (program p) (12*(digits.length+1)) s t ∧ Ready p N k base bs t ∧
      ((value digits = 0 ∧ t.pc = oldPc p 28) ∨
        ∃ after, value digits = value after+1 ∧ after.length = digits.length ∧ t.pc = oldPc p 56 ∧
          RawWord t.mem t.top (after ++ [true]) (t.ptr counterRoot)) := by
  let a := advance s (.move counterDigit counterRoot) (extraPc p 17)
  have sa : BoundedSteps (program p) 1 s a := BoundedSteps.act entry ((program_extra p 16).trans rfl)
  have forward : a.ptr counterDigit = s.ptr counterRoot := by simp [a,advance,applyAct]
  have keeps (i : Fin 32) (h : i ≠ counterDigit) : a.ptr i = s.ptr i := by
    simp [a,advance,applyAct,Function.update_of_ne h]
  have anull := (keeps noneReg (by decide)).trans ready.null
  have araw : RawWord a.mem a.top (digits ++ [true]) (a.ptr counterDigit) := by rwa [forward]
  obtain ⟨mid,work,kept,found⟩ := seek_steps rfl anull araw
  have saved (i : Fin 32) (h : i ≠ counterDigit) (j : i ≠ nextDigit) : mid.ptr i = s.ptr i :=
    (kept.ptr i h j).trans (keeps i h)
  have midReady : Ready p N k base bs mid := by
    apply ready_grow ready
    · exact ⟨Nat.le_of_eq kept.top.symm,fun i _ => congrFun kept.mem i⟩
    · intro i hi
      rcases hi with h|rfl
      · exact saved i (by intro e; have := congrArg Fin.val e; change i.val = 29 at this; omega)
          (by intro e; have := congrArg Fin.val e; change i.val = 30 at this; omega)
      · exact saved _ (by decide) (by decide)
    · exact kept.input
    · exact kept.out
  cases found with
  | zero z pc => exact ⟨mid,(sa.trans work).weaken (by omega),midReady,Or.inl ⟨z,pc⟩⟩
  | found n xs shape pc walk oneBound one high =>
    have start : mid.ptr counterRoot = a.ptr counterDigit :=
      (saved counterRoot (by decide) (by decide)).trans forward.symm
    have walk' : ZeroRun mid.mem mid.top n (mid.ptr counterRoot) (mid.ptr counterDigit) := by
      rw [start,kept.mem,kept.top]
      exact walk
    obtain ⟨t,write,draw,copyKept,result⟩ := copy_steps pc walk' oneBound one high
    have width : digits.length = n+xs.length+1 := by
      rw [shape]
      simp only [List.length_append,List.length_replicate,List.length_cons]
      omega
    have finalReady : Ready p N k base bs t := by
      apply ready_grow midReady copyKept.grows _ copyKept.input copyKept.out
      intro i hi
      rcases hi with h|rfl
      · refine copyKept.ptr i ?_ ?_ ?_ ?_ <;> intro e <;> have := congrArg Fin.val e
        · change i.val = 28 at this; omega
        · change i.val = 6 at this; omega
        · change i.val = 7 at this; omega
        · change i.val = 8 at this; omega
      · exact copyKept.ptr _ (by decide) (by decide) (by decide) (by decide)
    refine ⟨t,((sa.trans work).trans write).weaken (by omega),finalReady,
      Or.inr ⟨List.replicate n true ++ false :: xs,?_,?_,draw,?_⟩⟩
    · rw [shape]; exact borrow_value n xs
    · simp only [List.length_append,List.length_replicate,List.length_cons]; omega
    · simpa only [List.append_assoc,List.cons_append] using result

end BitYBatch
