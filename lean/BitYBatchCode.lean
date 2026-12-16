module

public import BitYBatchBase

@[expose] public section

/-! The batched program preserves the mount, argument preparation, tree
evaluator and output instructions. It reads from one binary countdown. -/
namespace BitYBatch

open BitXHeap BitXHeap.Tree BitXCode
open BitXCursor.Heap (numberTree stageTree seenHead seenLast scratchLast bitReg source noneReg)

abbrev ExtraLabels := 35

def labels (p : T) := BitXCursor.Heap.labels p + ExtraLabels

def liftPc (p : T) (i : Fin (BitXCursor.Heap.labels p)) : Fin (labels p) :=
  Fin.castAdd ExtraLabels i

def oldPc (p : T) (i : Fin BitXCursor.Heap.WrapperLabels) : Fin (labels p) :=
  liftPc p (BitXCursor.Heap.outerPc p i)

def extraPc (p : T) (i : Fin ExtraLabels) : Fin (labels p) :=
  Fin.natAdd (BitXCursor.Heap.labels p) i

def counterRoot : Fin 32 := 28
def counterDigit : Fin 32 := 29
def nextDigit : Fin 32 := 30
def newSuffix : Fin 32 := 6
def copyDigit : Fin 32 := 7
def newDigit : Fin 32 := 8

def tagAppendPc (p : T) (i : Fin 7) : Fin (labels p) :=
  extraPc p ⟨8+i.val,by change 8+i.val < 35; omega⟩

def fairAppendPc (p : T) (i : Fin 7) : Fin (labels p) :=
  liftPc p (BitXCursor.Heap.appendPc p i)

def extraCode (p : T) (i : Fin ExtraLabels) : Op 32 (labels p) :=
  let pc := extraPc p
  if h : 8 ≤ i.val ∧ i.val < 15 then
    BitXCursor.Heap.appendCode stageTree scratchLast (tagAppendPc p) (pc 2) ⟨i.val-8,by omega⟩
  else
    match i.val with
    | 0 => .act (.clear stageTree) (pc 1)
    | 1 => .act (.clear scratchLast) (pc 2)
    | 2 => .act (.peek bitReg source) (pc 3)
    | 3 => .test bitReg (pc 4) (pc 5)
    | 4 => .act (.follow counterRoot source false) (pc 16)
    | 5 => .act (.follow source source false) (pc 6)
    | 6 => .act (.peek bitReg source) (pc 7)
    | 7 => .act (.follow source source false) (pc 8)
    | 16 => .act (.move counterDigit counterRoot) (pc 17)
    | 17 => .act (.follow nextDigit counterDigit false) (pc 18)
    | 18 => .equal nextDigit noneReg (pc 19) (oldPc p 28)
    | 19 => .act (.peek bitReg counterDigit) (pc 20)
    | 20 => .test bitReg (pc 21) (pc 22)
    | 21 => .act (.move counterDigit nextDigit) (pc 17)
    | 22 => .act (.fresh newSuffix) (pc 23)
    | 23 => .act (.link newSuffix nextDigit false) (pc 24)
    | 24 => .act (.move copyDigit counterRoot) (pc 25)
    | 25 => .equal copyDigit counterDigit (pc 26) (pc 34)
    | 26 => .act (.fresh newDigit) (pc 27)
    | 27 => .act (.set bitReg true) (pc 28)
    | 28 => .act (.poke newDigit bitReg) (pc 29)
    | 29 => .act (.link newDigit newSuffix false) (pc 30)
    | 30 => .act (.move newSuffix newDigit) (pc 31)
    | 31 => .act (.follow copyDigit copyDigit false) (pc 25)
    | 34 => .act (.move counterRoot newSuffix) (oldPc p 56)
    | _ => .fail

def oldCode (p : T) (i : Fin (BitXCursor.Heap.labels p)) : Op 32 (labels p) :=
  if i = BitXCursor.Heap.outerPc p 15 then
    .act (.move source 1) (extraPc p 0)
  else if i = BitXCursor.Heap.outerPc p 36 then
    .equal 4 noneReg (oldPc p 37) (oldPc p 64)
  else if i = BitXCursor.Heap.outerPc p 63 then
    .act (.move seenLast BitXCursor.Heap.nextCell) (extraPc p 16)
  else
    Op.relabel (liftPc p) ((BitXCursor.Heap.program p).code i)

def program (p : T) : Program 32 (labels p) where
  code := Fin.addCases (oldCode p) (extraCode p)
  entry := liftPc p (BitXCursor.Heap.mountPc p 0)
  number := 0
  index := 1
  distinct := by decide

@[simp] theorem program_extra (p : T) (i : Fin ExtraLabels) :
    (program p).code (extraPc p i) = extraCode p i := by
  simp only [program,extraPc,Fin.addCases_right]

@[simp] theorem program_old (p : T) (i : Fin (BitXCursor.Heap.labels p)) :
    (program p).code (liftPc p i) = oldCode p i := by
  simp only [program,liftPc,Fin.addCases_left]

private theorem outer_inj (p : T) : Function.Injective (BitXCursor.Heap.outerPc p) := by
  intro a b h
  apply Fin.ext
  have e := congrArg Fin.val h
  change (BitXCursor.Heap.mountOps p).length + (128+a.val) =
    (BitXCursor.Heap.mountOps p).length + (128+b.val) at e
  omega

theorem unaltered_outer (p : T) (i : Fin BitXCursor.Heap.WrapperLabels)
    (a : i.val ≠ 15) (b : i.val ≠ 36) (c : i.val ≠ 63) :
    (program p).code (oldPc p i) = Op.relabel (liftPc p) (BitXCursor.Heap.outerCode p i) := by
  have ne (j : Fin BitXCursor.Heap.WrapperLabels) (h : i.val ≠ j.val) :
      BitXCursor.Heap.outerPc p i ≠ BitXCursor.Heap.outerPc p j := fun eq =>
    h (congrArg Fin.val (outer_inj p eq))
  simp only [oldPc,program_old,oldCode,ite_eq_right (ne 15 a),ite_eq_right (ne 36 b),
    ite_eq_right (ne 63 c),BitXCursor.Heap.program_outer]

theorem output_code (p : T) (i : Fin BitXCursor.Heap.WrapperLabels)
    (h : 37 ≤ i.val ∧ i.val ≤ 55 ∨ 64 ≤ i.val ∧ i.val ≤ 65) :
    (program p).code (oldPc p i) = Op.relabel (liftPc p) (BitXCursor.Heap.outerCode p i) :=
  unaltered_outer p i (by omega) (by omega) (by omega)

theorem decode_code (p : T) : (program p).code (oldPc p 15) = .act (.move source 1) (extraPc p 0) := by
  simp [oldPc,oldCode]

theorem dispatch_code (p : T) :
    (program p).code (oldPc p 36) = .equal 4 noneReg (oldPc p 37) (oldPc p 64) := by
  have ne : BitXCursor.Heap.outerPc p 36 ≠ BitXCursor.Heap.outerPc p 15 := fun eq =>
    (by decide : (36 : Fin 69) ≠ 15) (outer_inj p eq)
  simp [oldPc,oldCode,ne]

theorem draw_code (p : T) :
    (program p).code (oldPc p 56) = .draw bitReg (fairAppendPc p 0) :=
  (unaltered_outer p 56 (by decide) (by decide) (by decide)).trans rfl

theorem program_mount (p : T) (i : ℕ) (hi : i < (BitXCursor.Heap.mountOps p).length) :
    (program p).code (liftPc p (BitXCursor.Heap.mountPc p i)) =
      .act (BitXCursor.Heap.mountOps p)[i] (liftPc p (BitXCursor.Heap.mountPc p (i+1))) := by
  have pc : BitXCursor.Heap.mountPc p i =
      Fin.castAdd (128 + BitXCursor.Heap.WrapperLabels)
        (⟨i,hi⟩ : Fin (BitXCursor.Heap.mountOps p).length) :=
    dite_eq_left hi (t := fun h => Fin.castAdd (128 + BitXCursor.Heap.WrapperLabels)
      (⟨i,h⟩ : Fin (BitXCursor.Heap.mountOps p).length)) (e := fun _ => BitXCursor.Heap.outerPc p 0)
  have ne (j : Fin BitXCursor.Heap.WrapperLabels) :
      BitXCursor.Heap.mountPc p i ≠ BitXCursor.Heap.outerPc p j := by
    intro eq
    rw [pc] at eq
    have e := congrArg Fin.val eq
    change i = (BitXCursor.Heap.mountOps p).length + (128+j.val) at e
    omega
  simp only [program_old,oldCode,ite_eq_right (ne 15),ite_eq_right (ne 36),ite_eq_right (ne 63),
    BitXCursor.Heap.program_mount p i hi,Op.relabel]

theorem mount_stop (p : T) :
    liftPc p (BitXCursor.Heap.mountPc p (BitXCursor.Heap.mountOps p).length) = oldPc p 0 := by
  have eq : BitXCursor.Heap.mountPc p (BitXCursor.Heap.mountOps p).length =
      BitXCursor.Heap.outerPc p 0 :=
    dite_eq_right (Nat.lt_irrefl _) (t := fun h => Fin.castAdd (128 + BitXCursor.Heap.WrapperLabels)
      (⟨(BitXCursor.Heap.mountOps p).length,h⟩ : Fin (BitXCursor.Heap.mountOps p).length))
        (e := fun _ => BitXCursor.Heap.outerPc p 0)
  exact congrArg (liftPc p) eq

theorem program_core (p : T) (i : Fin 128) :
    (program p).code (liftPc p (BitXCursor.Heap.corePc p i)) =
      core (liftPc p ∘ BitXCursor.Heap.corePc p) (oldPc p 36) i := by
  have ne (j : Fin BitXCursor.Heap.WrapperLabels) :
      BitXCursor.Heap.corePc p i ≠ BitXCursor.Heap.outerPc p j := by
    intro eq
    have e := congrArg Fin.val eq
    change (BitXCursor.Heap.mountOps p).length + i.val =
      (BitXCursor.Heap.mountOps p).length + (128+j.val) at e
    omega
  simp only [program_old,oldCode,ite_eq_right (ne 15),ite_eq_right (ne 36),ite_eq_right (ne 63),
    BitXCursor.Heap.program_core]
  fin_cases i <;> rfl

theorem program_number (p : T) (i : Fin 13) :
    (program p).code (liftPc p (BitXCursor.Heap.numberPc p i)) =
      BitXCursor.Heap.convertCode 0 numberTree (liftPc p ∘ BitXCursor.Heap.numberPc p) (oldPc p 15) i := by
  let j : Fin BitXCursor.Heap.WrapperLabels := ⟨2+i.val,by change 2+i.val < 69; omega⟩
  have code := unaltered_outer p j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)
  change (program p).code (liftPc p (BitXCursor.Heap.numberPc p i)) =
    Op.relabel (liftPc p) (BitXCursor.Heap.outerCode p j) at code
  have underlying : BitXCursor.Heap.outerCode p j =
      BitXCursor.Heap.convertCode 0 numberTree (BitXCursor.Heap.numberPc p) (BitXCursor.Heap.outerPc p 15) i :=
    (BitXCursor.Heap.program_outer p j).symm.trans (BitXCursor.Heap.program_number p i)
  rw [code,underlying]
  fin_cases i <;> rfl

theorem tag_append_code (p : T) (i : Fin 7) :
    (program p).code (tagAppendPc p i) =
      BitXCursor.Heap.appendCode stageTree scratchLast (tagAppendPc p) (extraPc p 2) i := by
  rw [tagAppendPc,program_extra]
  unfold extraCode
  have fit : 8 ≤ (8+i.val) ∧ 8+i.val < 15 := by omega
  rw [dite_eq_left fit]
  congr 1
  apply Fin.ext
  simp

theorem fair_append_code (p : T) (i : Fin 7) :
    (program p).code (fairAppendPc p i) =
      BitXCursor.Heap.appendCode seenHead seenLast (fairAppendPc p) (extraPc p 16) i := by
  let j : Fin BitXCursor.Heap.WrapperLabels := ⟨57+i.val,by change 57+i.val < 69; omega⟩
  by_cases h : i.val = 6
  · have h' : i = 6 := Fin.ext h
    subst i
    rw [fairAppendPc,program_old]
    rw [show BitXCursor.Heap.appendPc p 6 = BitXCursor.Heap.outerPc p 63 from rfl]
    unfold oldCode
    have ne (q : Fin BitXCursor.Heap.WrapperLabels) (hq : (63 : ℕ) ≠ q.val) :
        BitXCursor.Heap.outerPc p 63 ≠ BitXCursor.Heap.outerPc p q := fun eq =>
      hq (congrArg Fin.val (outer_inj p eq))
    simp only [ite_eq_right (ne 15 (by decide)),ite_eq_right (ne 36 (by decide)),ite_eq_left rfl] <;> rfl
  · have code := unaltered_outer p j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega)
    change (program p).code (fairAppendPc p i) =
      Op.relabel (liftPc p) (BitXCursor.Heap.outerCode p j) at code
    have underlying : BitXCursor.Heap.outerCode p j =
        BitXCursor.Heap.appendCode seenHead seenLast (BitXCursor.Heap.appendPc p)
          (BitXCursor.Heap.inspectPc p) i :=
      (BitXCursor.Heap.program_outer p j).symm.trans (BitXCursor.Heap.program_append p i)
    rw [code,underlying]
    fin_cases i <;> first | rfl | contradiction

end BitYBatch
