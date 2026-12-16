module

public import BitTapeDivideCore

@[expose] public section

/-! Wire the literal field, one pair of high-degree buffers and the
arithmetic units to the same finite set of tapes. -/
namespace BitTape.Divide
set_option maxRecDepth 20000
set_option synthInstance.maxSize 18000
set_option maxHeartbeats 2500000

def aDegreePort : Ports Degree.Stack Stack where
  slot
    | .src => .inl .a
    | .size => .inl .count
    | .trimmed => .inl .sel
    | .lead => .inl .c
    | .work => .inr .s0
  owner
    | .inl .a => some (.src)
    | .inl .count => some (.size)
    | .inl .sel => some (.trimmed)
    | .inl .c => some (.lead)
    | .inr .s0 => some (.work)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (j|j) i h <;> cases j <;> first | contradiction | (cases h; rfl)

theorem aDegree_put (m : Mem) (a count sel c : L) :
    aDegreePort.put (bank m) (Degree.setup a count sel c) = bank {m with a,count,sel,c} := by
  funext i; rcases i with i|i <;> cases i <;> rfl

def bDegreePort : Ports Degree.Stack Stack where
  slot
    | .src => .inl .b
    | .size => .inl .high
    | .trimmed => .inl .den
    | .lead => .inl .t
    | .work => .inr .s0
  owner
    | .inl .b => some (.src)
    | .inl .high => some (.size)
    | .inl .den => some (.trimmed)
    | .inl .t => some (.lead)
    | .inr .s0 => some (.work)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (j|j) i h <;> cases j <;> first | contradiction | (cases h; rfl)

theorem bDegree_put (m : Mem) (b high den t : L) :
    bDegreePort.put (bank m) (Degree.setup b high den t) = bank {m with b,high,den,t} := by
  funext i; rcases i with i|i <;> cases i <;> rfl

def invertPort : Ports FieldInverse.Stack Stack where
  slot
    | none => .inr .s0
    | some none => .inl .t
    | some (some .literal) => .inl .f
    | some (some .left) => .inr .s1
    | some (some .right) => .inr .s2
    | some (some .dst) => .inl .inv
    | some (some .masks) => .inr .s3
    | some (some .aux0) => .inr .s4
    | some (some .aux1) => .inr .s5
    | some (some .aux2) => .inr .s6
    | some (some .aux3) => .inr .s7
    | some (some .aux4) => .inr .s8
    | some (some .aux5) => .inr .s9
  owner
    | .inr .s0 => some (none)
    | .inl .t => some (some none)
    | .inl .f => some (some (some .literal))
    | .inr .s1 => some (some (some .left))
    | .inr .s2 => some (some (some .right))
    | .inl .inv => some (some (some .dst))
    | .inr .s3 => some (some (some .masks))
    | .inr .s4 => some (some (some .aux0))
    | .inr .s5 => some (some (some .aux1))
    | .inr .s6 => some (some (some .aux2))
    | .inr .s7 => some (some (some .aux3))
    | .inr .s8 => some (some (some .aux4))
    | .inr .s9 => some (some (some .aux5))
    | _ => none
  own := by rintro (_|(_|i)) <;> first | rfl | (cases i <;> rfl)
  unique := by
    rintro (j|j) i h <;> cases j <;> first | contradiction | (cases h; rfl)

theorem invert_put (m : Mem) (t f inv : L) :
    invertPort.put (bank m) (FieldInverse.setup f t inv) = bank {m with t,f,inv} := by
  funext i; rcases i with i|i <;> cases i <;> rfl

def copyPort : Ports Pad.Stack Stack where
  slot
    | .src => .inl .p
    | .skeleton => .inl .a
    | .temp => .inr .s0
    | .save => .inr .s1
  owner
    | .inl .p => some (.src)
    | .inl .a => some (.skeleton)
    | .inr .s0 => some (.temp)
    | .inr .s1 => some (.save)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (j|j) i h <;> cases j <;> first | contradiction | (cases h; rfl)

theorem copy_put (m : Mem) (p a : L) :
    copyPort.put (bank m) (Pad.store p a [] []) = bank {m with p,a} := by
  funext i; rcases i with i|i <;> cases i <;> rfl

def multPort : Ports FieldMul.Stack Stack where
  slot
    | .literal => .inl .f
    | .left => .inl .sel
    | .right => .inl .inv
    | .dst => .inl .c
    | .masks => .inr .s0
    | .aux0 => .inr .s1
    | .aux1 => .inr .s2
    | .aux2 => .inr .s3
    | .aux3 => .inr .s4
    | .aux4 => .inr .s5
    | .aux5 => .inr .s6
  owner
    | .inl .f => some (.literal)
    | .inl .sel => some (.left)
    | .inl .inv => some (.right)
    | .inl .c => some (.dst)
    | .inr .s0 => some (.masks)
    | .inr .s1 => some (.aux0)
    | .inr .s2 => some (.aux1)
    | .inr .s3 => some (.aux2)
    | .inr .s4 => some (.aux3)
    | .inr .s5 => some (.aux4)
    | .inr .s6 => some (.aux5)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (j|j) i h <;> cases j <;> first | contradiction | (cases h; rfl)

theorem mult_put (m : Mem) (f sel inv c : L) :
    multPort.put (bank m) (FieldMul.setup f sel inv c) = bank {m with f,sel,inv,c} := by
  funext i; rcases i with i|i <;> cases i <;> rfl

def scalePort : Ports FieldScale.Stack Stack where
  slot
    | .inl .literal => .inl .f
    | .inl .left => .inl .c
    | .inl .right => .inr .s0
    | .inl .dst => .inr .s1
    | .inl .masks => .inr .s2
    | .inl .aux0 => .inr .s3
    | .inl .aux1 => .inr .s4
    | .inl .aux2 => .inr .s5
    | .inl .aux3 => .inr .s6
    | .inl .aux4 => .inr .s7
    | .inl .aux5 => .inr .s8
    | .inr .src => .inl .den
    | .inr .save => .inr .s9
    | .inr .tmp => .inr .s10
    | .inr .acc => .inr .s11
    | .inr .dst => .inl .t
  owner
    | .inl .f => some (.inl .literal)
    | .inl .c => some (.inl .left)
    | .inr .s0 => some (.inl .right)
    | .inr .s1 => some (.inl .dst)
    | .inr .s2 => some (.inl .masks)
    | .inr .s3 => some (.inl .aux0)
    | .inr .s4 => some (.inl .aux1)
    | .inr .s5 => some (.inl .aux2)
    | .inr .s6 => some (.inl .aux3)
    | .inr .s7 => some (.inl .aux4)
    | .inr .s8 => some (.inl .aux5)
    | .inl .den => some (.inr .src)
    | .inr .s9 => some (.inr .save)
    | .inr .s10 => some (.inr .tmp)
    | .inr .s11 => some (.inr .acc)
    | .inl .t => some (.inr .dst)
    | _ => none
  own := by rintro (i|i) <;> cases i <;> rfl
  unique := by
    rintro (j|j) i h <;> cases j <;> first | contradiction | (cases h; rfl)

theorem scale_put (m : Mem) (f c den t : L) :
    scalePort.put (bank m) (FieldScale.setup f c den t) = bank {m with f,c,den,t} := by
  funext i; rcases i with i|i <;> cases i <;> rfl

def addPort : Ports PolyPlus.Stack Stack where
  slot
    | .left => .inl .p
    | .right => .inl .t
    | .dst => .inl .u
    | .oldLeft => .inr .s0
    | .oldRight => .inr .s1
    | .buffer => .inr .s2
  owner
    | .inl .p => some (.left)
    | .inl .t => some (.right)
    | .inl .u => some (.dst)
    | .inr .s0 => some (.oldLeft)
    | .inr .s1 => some (.oldRight)
    | .inr .s2 => some (.buffer)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (j|j) i h <;> cases j <;> first | contradiction | (cases h; rfl)

theorem add_put (m : Mem) (p t u : L) :
    addPort.put (bank m) (PolyPlus.setup p t u) = bank {m with p,t,u} := by
  funext i; rcases i with i|i <;> cases i <;> rfl

end BitTape.Divide
