module

public import BitTapeValidateProject
public import BitTapeValidateZero
public import BitTapeValidateMark
public import BitTapeValidateExit

@[expose] public section

/-! Both products share the prepared backward edge tape and the same
work tapes. The query and both zero templates remain resident. -/
namespace BitTape.Validate

inductive Stack where
  | edge
  | fieldZero
  | bitZero
  | query
  | z
  | x
  | work
  | status
  | a
  | b
  | c
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.edge,.fieldZero,.bitZero,.query,.z,.x,.work,.status,.a,.b,.c}
  complete i := by cases i <;> simp

structure Prepared where
  edge : List Cell
  fieldZero : List Cell
  bitZero : List Cell
  query : List Cell

def store (p : Prepared) (z x work status : List Cell) : Store Stack Cell
  | .edge => p.edge
  | .fieldZero => p.fieldZero
  | .bitZero => p.bitZero
  | .query => p.query
  | .z => z
  | .x => x
  | .work => work
  | .status => status
  | .a | .b | .c => []

def setup (p : Prepared) (z : List Cell) := store p z [] [] []

def passPort (one : Bool) : Ports Pass.Stack Stack where
  slot
    | none => if one then .bitZero else .fieldZero
    | some .edges => .edge
    | some .values => if one then .x else .z
    | some .oldEdges => .a
    | some .oldValues => .b
    | some .buffer => .c
    | some .result => .work
  owner
    | .fieldZero => if one then none else some none
    | .bitZero => if one then some none else none
    | .edge => some (some .edges)
    | .z => if one then none else some (some .values)
    | .x => if one then some (some .values) else none
    | .a => some (some .oldEdges)
    | .b => some (some .oldValues)
    | .c => some (some .buffer)
    | .work => some (some .result)
    | _ => none
  own := by
    rintro (_|i)
    · cases one <;> rfl
    · cases one <;> cases i <;> rfl
  unique := by
    rintro i (_|j) h
    · cases one <;> cases i <;> first | rfl | cases h
    · cases one <;> cases i <;> cases j <;> first | rfl | cases h

def locatePort : Ports Merge.Stack Stack where
  slot
    | .edges => .query
    | .values => .z
    | .oldEdges => .a
    | .oldValues => .b
    | .buffer => .c
    | .result => .work
  owner
    | .query => some .edges
    | .z => some .values
    | .a => some .oldEdges
    | .b => some .oldValues
    | .c => some .buffer
    | .work => some .result
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j h; cases i <;> cases j <;> first | rfl | cases h

def zeroPort : Ports Unit Stack where
  slot := fun _ => .work
  owner := fun i => if i = .work then some () else none
  own := fun _ => rfl
  unique := by intro i j h; cases i <;> first | rfl | cases h

def markPort : Ports Bool Stack where
  slot
    | false => .work
    | true => .status
  owner
    | .work => some false
    | .status => some true
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j h; cases i <;> cases j <;> first | rfl | cases h

def projectPort : Ports ProjectTape.Stack Stack where
  slot
    | .src => .z
    | .pos => .status
    | .oldSrc => .a
    | .oldPos => .b
    | .reverseOut => .c
    | .dst => .x
  owner
    | .z => some .src
    | .status => some .pos
    | .a => some .oldSrc
    | .b => some .oldPos
    | .c => some .reverseOut
    | .x => some .dst
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j h; cases i <;> cases j <;> first | rfl | cases h

def exitPort : Ports Bool Stack where
  slot
    | false => .x
    | true => .status
  owner
    | .x => some false
    | .status => some true
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j h; cases i <;> cases j <;> first | rfl | cases h

theorem field_store (p : Prepared) (z x u s : List Cell) :
    (passPort false).put (store p z x [] s) (Pass.store p.edge z p.fieldZero u) = store p z x u s := by
  funext i; cases i <;> rfl

theorem binary_store (p : Prepared) (z x u s : List Cell) :
    (passPort true).put (store p z x [] s) (Pass.store p.edge x p.bitZero u) = store p z x u s := by
  funext i; cases i <;> rfl

theorem locate_store (p : Prepared) (z x u s : List Cell) :
    locatePort.put (store p z x [] s) (Merge.setup p.query z u) = store p z x u s := by
  funext i; cases i <;> rfl

theorem zero_store (p : Prepared) (z x u s : List Cell) :
    zeroPort.put (store p z x [] s) (ZeroGate.store u) = store p z x u s := by
  funext i; cases i <;> rfl

theorem mark_store (p : Prepared) (z x u s : List Cell) :
    markPort.put (store p z x [] []) (MarkScan.store u s) = store p z x u s := by
  funext i; cases i <;> rfl

theorem project_store (p : Prepared) (z x j : List Cell) :
    projectPort.put (setup p []) (ProjectTape.setup z j x) = store p z x [] j := by
  funext i; cases i <;> rfl

theorem exit_store (p : Prepared) (z x s : List Cell) :
    exitPort.put (setup p z) (Exit.store x s) = store p z x [] s := by
  funext i; cases i <;> rfl

end BitTape.Validate
