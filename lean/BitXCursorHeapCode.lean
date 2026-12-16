module

public import BitXCursorHeapMount
public import BitXHeapCore

@[expose] public section

/-! Fixed control for mounting the numerical prefix inspector. Conversion,
argument construction, appending a fair bit, and emitting a divisor all use
the same elementary instruction dispatcher as the tree interpreter. -/
namespace BitXCursor.Heap

open BitXHeap BitXHeap.Tree BitXCode

def savedCode : Fin 32 := 16
def numberTree : Fin 32 := 17
def stageTree : Fin 32 := 18
def seenHead : Fin 32 := 19
def seenLast : Fin 32 := 20
def trueTag : Fin 32 := 21
def digit : Fin 32 := 22
def source : Fin 32 := 23
def scratchLast : Fin 32 := 24
def bitReg : Fin 32 := 25
def nextCell : Fin 32 := 26
def innerArg : Fin 32 := 27
def noneReg : Fin 32 := 31

def outputCode : Option (Option ℕ) → T
  | none => .nil
  | some none => .pair .nil .nil
  | some (some d) => .pair (.pair (T.bits (encode d.size d)) .nil) .nil

variable {l : ℕ}

/-- Allocate and append a single list cell. A false tag is the null handle.
The last pointer is null exactly when the list is empty. -/
def appendCode (head last : Fin 32) (pc : Fin 7 → Fin l) (done : Fin l) :
    Fin 7 → Op 32 l := fun i =>
  match i.val with
  | 0 => .act (.fresh nextCell) (pc 1)
  | 1 => .test bitReg (pc 3) (pc 2)
  | 2 => .act (.link nextCell trueTag false) (pc 3)
  | 3 => .equal last noneReg (pc 4) (pc 5)
  | 4 => .act (.link last nextCell true) (pc 6)
  | 5 => .act (.move head nextCell) (pc 6)
  | _ => .act (.move last nextCell) done

/-- Read each raw input node in low-digit order and form a list of tree tags. -/
def convertCode (input head : Fin 32) (pc : Fin 13 → Fin l) (done : Fin l) :
    Fin 13 → Op 32 l := fun i =>
  @Fin.addCases 6 7 (fun _ => Op 32 l) (fun j =>
    match j.val with
    | 0 => .act (.move source input) (pc 1)
    | 1 => .act (.clear head) (pc 2)
    | 2 => .act (.clear scratchLast) (pc 3)
    | 3 => .equal source noneReg (pc 4) done
    | 4 => .act (.peek bitReg source) (pc 5)
    | _ => .act (.follow source source false) (pc 6))
    (appendCode head scratchLast (fun j => pc (Fin.natAdd 6 j)) (pc 3)) i

/-- Labels outside the pure tree interpreter and the fixed code mount. -/
abbrev WrapperLabels := 69

def labels (p : T) := (mountOps p).length + (128 + WrapperLabels)

def outerPc (p : T) (i : Fin WrapperLabels) : Fin (labels p) :=
  Fin.natAdd (mountOps p).length (Fin.natAdd 128 i)

def corePc (p : T) (i : Fin 128) : Fin (labels p) :=
  Fin.natAdd (mountOps p).length (Fin.castAdd WrapperLabels i)

def mountPc (p : T) (i : ℕ) : Fin (labels p) :=
  if hi : i < (mountOps p).length then Fin.castAdd (128 + WrapperLabels) ⟨i,hi⟩ else outerPc p 0

def numberPc (p : T) (i : Fin 13) : Fin (labels p) :=
  outerPc p ⟨2+i.val,by change 2+i.val < 69; omega⟩

def stagePc (p : T) (i : Fin 13) : Fin (labels p) :=
  outerPc p ⟨15+i.val,by change 15+i.val < 69; omega⟩

def drawPc (p : T) : Fin (labels p) := outerPc p 56
def inspectPc (p : T) : Fin (labels p) := outerPc p 28
def inspectDonePc (p : T) : Fin (labels p) := outerPc p 36
def appendPc (p : T) (i : Fin 7) : Fin (labels p) :=
  outerPc p ⟨57+i.val,by change 57+i.val < 69; omega⟩

def outerCode (p : T) (i : Fin WrapperLabels) : Op 32 (labels p) :=
  let atLabel := outerPc p
  if first : 2 ≤ i.val ∧ i.val < 15 then
    convertCode 0 numberTree (numberPc p) (atLabel 15) ⟨i.val-2,by omega⟩
  else if second : 15 ≤ i.val ∧ i.val < 28 then
    convertCode 1 stageTree (stagePc p) (inspectPc p) ⟨i.val-15,by omega⟩
  else if append : 57 ≤ i.val ∧ i.val < 64 then
    appendCode seenHead seenLast (appendPc p) (inspectPc p) ⟨i.val-57,by omega⟩
  else
    match i.val with
    | 0 => .act (.move savedCode codeHandle) (atLabel 1)
    | 1 => .act (.fresh trueTag) (atLabel 66)
    | 28 => .act (.fresh innerArg) (atLabel 29)
    | 29 => .act (.link innerArg stageTree false) (atLabel 30)
    | 30 => .act (.link innerArg seenHead true) (atLabel 31)
    | 31 => .act (.fresh 3) (atLabel 32)
    | 32 => .act (.link 3 numberTree false) (atLabel 33)
    | 33 => .act (.link 3 innerArg true) (atLabel 34)
    | 34 => .act (.move 2 savedCode) (atLabel 35)
    | 35 => .act (.clear 5) (corePc p 0)
    | 36 => .equal 4 noneReg (atLabel 37) (drawPc p)
    | 37 => .act (.follow digit 4 false) (atLabel 38)
    | 38 => .equal digit noneReg (atLabel 39) (atLabel 64)
    | 39 => .act (.follow source digit false) (atLabel 40)
    | 40 => .act (.clear scratchLast) (atLabel 41)
    | 41 => .equal source noneReg (atLabel 42) (atLabel 49)
    | 42 => .act (.follow digit source false) (atLabel 43)
    | 43 => .act (.follow source source true) (atLabel 44)
    | 44 => .act (.fresh nextCell) (atLabel 45)
    | 45 => .act (.link nextCell digit false) (atLabel 46)
    | 46 => .act (.link nextCell scratchLast true) (atLabel 47)
    | 47 => .act (.move scratchLast nextCell) (atLabel 41)
    | 49 => .equal scratchLast noneReg (atLabel 50) (atLabel 65)
    | 50 => .act (.follow digit scratchLast false) (atLabel 51)
    | 51 => .act (.follow scratchLast scratchLast true) (atLabel 52)
    | 52 => .equal digit noneReg (atLabel 53) (atLabel 54)
    | 53 => .act (.set bitReg true) (atLabel 55)
    | 54 => .act (.set bitReg false) (atLabel 55)
    | 55 => .act (.emit bitReg) (atLabel 49)
    | 56 => .draw bitReg (appendPc p 0)
    | 65 => .answer
    | 66 => .act (.clear seenHead) (atLabel 67)
    | 67 => .act (.clear seenLast) (atLabel 68)
    | 68 => .act (.clear noneReg) (atLabel 2)
    | _ => .fail

def program (p : T) : Program 32 (labels p) where
  code := Fin.addCases (fun i => .act (mountOps p)[i.val] (mountPc p (i.val+1)))
    (Fin.addCases (core (corePc p) (inspectDonePc p)) (outerCode p))
  entry := mountPc p 0
  number := 0
  index := 1
  distinct := by decide

@[simp] theorem program_outer (p : T) (i : Fin WrapperLabels) :
    (program p).code (outerPc p i) = outerCode p i := by
  simp only [program,outerPc,Fin.addCases_right]

@[simp] theorem program_core (p : T) (i : Fin 128) :
    (program p).code (corePc p i) = core (corePc p) (inspectDonePc p) i := by
  simp only [program,corePc,Fin.addCases_right,Fin.addCases_left]

theorem program_mount (p : T) (i : ℕ) (hi : i < (mountOps p).length) :
    (program p).code (mountPc p i) = .act (mountOps p)[i] (mountPc p (i+1)) := by
  have pc : mountPc p i = Fin.castAdd (128 + WrapperLabels)
      (⟨i,hi⟩ : Fin (mountOps p).length) := by
    exact dite_eq_left hi
      (t := fun h => Fin.castAdd (128 + WrapperLabels) (⟨i,h⟩ : Fin (mountOps p).length))
      (e := fun _ => outerPc p 0)
  rw [pc]
  simp only [program,Fin.addCases_left]

theorem program_number (p : T) (i : Fin 13) :
    (program p).code (numberPc p i) = convertCode 0 numberTree (numberPc p) (outerPc p 15) i := by
  rw [numberPc,program_outer]
  unfold outerCode
  have fit : 2 ≤ (2+i.val) ∧ 2+i.val < 15 := by omega
  rw [dite_eq_left fit]
  congr 1
  apply Fin.ext
  simp

theorem program_stage (p : T) (i : Fin 13) :
    (program p).code (stagePc p i) = convertCode 1 stageTree (stagePc p) (inspectPc p) i := by
  rw [stagePc,program_outer]
  unfold outerCode
  have away : ¬ (2 ≤ (15+i.val) ∧ 15+i.val < 15) := by omega
  have fit : 15 ≤ (15+i.val) ∧ 15+i.val < 28 := by omega
  rw [dite_eq_right away,dite_eq_left fit]
  congr 1
  apply Fin.ext
  simp

theorem program_append (p : T) (i : Fin 7) :
    (program p).code (appendPc p i) = appendCode seenHead seenLast (appendPc p) (inspectPc p) i := by
  rw [appendPc,program_outer]
  unfold outerCode
  have away₁ : ¬ (2 ≤ (57+i.val) ∧ 57+i.val < 15) := by omega
  have away₂ : ¬ (15 ≤ (57+i.val) ∧ 57+i.val < 28) := by omega
  have fit : 57 ≤ (57+i.val) ∧ 57+i.val < 64 := by omega
  rw [dite_eq_right away₁,dite_eq_right away₂,dite_eq_left fit]
  congr 1
  apply Fin.ext
  simp

theorem segment_mount (p : T) (s : State 32 (labels p)) (h : s.pc = mountPc p 0) :
    Segment (program p) s {straight (mountOps p) s with pc := outerPc p 0} := by
  have result := straight_segment (mountOps p) (mountPc p) h (program_mount p)
  have stop : mountPc p (mountOps p).length = outerPc p 0 := by
    exact dite_eq_right (Nat.lt_irrefl _)
      (t := fun h => Fin.castAdd (128 + WrapperLabels) (⟨(mountOps p).length,h⟩ : Fin (mountOps p).length))
      (e := fun _ => outerPc p 0)
  simpa only [stop] using result

end BitXCursor.Heap
