module

public import BitTapeObserve
public import BitTapeOrient
public import BitTapeZero
public import BitTapeScaleMathPrepareRule

@[expose] public section

/-! One fixed layout for preparation and observation. The tally
becomes the output. The same blank area accommodates each mask
builder and later the product and observation work tapes. -/
namespace BitTape.Site
abbrev L := List Cell
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
inductive Stack where
  | fwEdge | fwZero | fwMasks | bwEdge | bwZero | bwMasks | vector | middle | product | a | b | c | reader | zero | out | count | dRaw | eRaw | uRaw | literal | temp
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.fwEdge,.fwZero,.fwMasks,.bwEdge,.bwZero,.bwMasks,.vector,.middle,.product,.a,.b,.c,.reader,.zero,.out,.count,.dRaw,.eRaw,.uRaw,.literal,.temp},by intro i; cases i <;> simp⟩

structure Layout where
  fwEdge : L := []
  fwZero : L := []
  fwMasks : L := []
  bwEdge : L := []
  bwZero : L := []
  bwMasks : L := []
  vector : L := []
  middle : L := []
  product : L := []
  a : L := []
  b : L := []
  c : L := []
  reader : L := []
  zero : L := []
  out : L := []
  count : L := []
  dRaw : L := []
  eRaw : L := []
  uRaw : L := []
  literal : L := []
  temp : L := []

def bank (v : Layout) : Store Stack Cell
  | .fwEdge => v.fwEdge
  | .fwZero => v.fwZero
  | .fwMasks => v.fwMasks
  | .bwEdge => v.bwEdge
  | .bwZero => v.bwZero
  | .bwMasks => v.bwMasks
  | .vector => v.vector
  | .middle => v.middle
  | .product => v.product
  | .a => v.a
  | .b => v.b
  | .c => v.c
  | .reader => v.reader
  | .zero => v.zero
  | .out => v.out
  | .count => v.count
  | .dRaw => v.dRaw
  | .eRaw => v.eRaw
  | .uRaw => v.uRaw
  | .literal => v.literal
  | .temp => v.temp

def orient : Ports Orient.Stack Stack where
  slot
    | .src => .fwEdge
    | .dest => .bwEdge
    | .back => .product
    | .scratch => .out
  owner
    | .fwEdge => some (.src)
    | .bwEdge => some (.dest)
    | .product => some (.back)
    | .out => some (.scratch)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    intro j i h
    cases j <;> cases i <;> first | rfl | cases h

def rowZero : Ports Zero.Stack Stack where
  slot
    | .src => .fwZero
    | .counter => .a
    | .payload => .b
    | .scratch => .product
    | .reverseOut => .out
  owner
    | .fwZero => some (.src)
    | .a => some (.counter)
    | .b => some (.payload)
    | .product => some (.scratch)
    | .out => some (.reverseOut)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    intro j i h
    cases j <;> cases i <;> first | rfl | cases h

def colZero : Ports Zero.Stack Stack where
  slot
    | .src => .bwZero
    | .counter => .c
    | .payload => .middle
    | .scratch => .product
    | .reverseOut => .out
  owner
    | .bwZero => some (.src)
    | .c => some (.counter)
    | .middle => some (.payload)
    | .product => some (.scratch)
    | .out => some (.reverseOut)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    intro j i h
    cases j <;> cases i <;> first | rfl | cases h

def rowMask : Ports MaskPrepare.Stack Stack where
  slot
    | none => .literal
    | some .src => .dRaw
    | some .mod => .a
    | some .srcRev => .b
    | some .modRev => .c
    | some .work => .middle
    | some .tmp => .product
    | some .fuel => .out
    | some .acc => .temp
    | some .dst => .fwMasks
  owner
    | .literal => some (none)
    | .dRaw => some (some .src)
    | .a => some (some .mod)
    | .b => some (some .srcRev)
    | .c => some (some .modRev)
    | .middle => some (some .work)
    | .product => some (some .tmp)
    | .out => some (some .fuel)
    | .temp => some (some .acc)
    | .fwMasks => some (some .dst)
    | _ => none
  own := by rintro (_|j)
            · rfl
            · cases j <;> rfl
  unique := by
    rintro j (_|i) h
    · cases j <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

def colMask : Ports MaskPrepare.Stack Stack where
  slot
    | none => .literal
    | some .src => .eRaw
    | some .mod => .a
    | some .srcRev => .b
    | some .modRev => .c
    | some .work => .middle
    | some .tmp => .product
    | some .fuel => .out
    | some .acc => .temp
    | some .dst => .bwMasks
  owner
    | .literal => some (none)
    | .eRaw => some (some .src)
    | .a => some (some .mod)
    | .b => some (some .srcRev)
    | .c => some (some .modRev)
    | .middle => some (some .work)
    | .product => some (some .tmp)
    | .out => some (some .fuel)
    | .temp => some (some .acc)
    | .bwMasks => some (some .dst)
    | _ => none
  own := by rintro (_|j)
            · rfl
            · cases j <;> rfl
  unique := by
    rintro j (_|i) h
    · cases j <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

def obsMask : Ports MaskPrepare.Stack Stack where
  slot
    | none => .literal
    | some .src => .uRaw
    | some .mod => .a
    | some .srcRev => .b
    | some .modRev => .c
    | some .work => .middle
    | some .tmp => .product
    | some .fuel => .out
    | some .acc => .temp
    | some .dst => .reader
  owner
    | .literal => some (none)
    | .uRaw => some (some .src)
    | .a => some (some .mod)
    | .b => some (some .srcRev)
    | .c => some (some .modRev)
    | .middle => some (some .work)
    | .product => some (some .tmp)
    | .out => some (some .fuel)
    | .temp => some (some .acc)
    | .reader => some (some .dst)
    | _ => none
  own := by rintro (_|j)
            · rfl
            · cases j <;> rfl
  unique := by
    rintro j (_|i) h
    · cases j <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

def observer : Ports Observe.Stack Stack where
  slot
    | none => .count
    | some .fwEdge => .fwEdge
    | some .fwZero => .fwZero
    | some .fwMasks => .fwMasks
    | some .bwEdge => .bwEdge
    | some .bwZero => .bwZero
    | some .bwMasks => .bwMasks
    | some .vector => .vector
    | some .middle => .middle
    | some .product => .product
    | some .a => .a
    | some .b => .b
    | some .c => .c
    | some .reader => .reader
    | some .zero => .zero
    | some .out => .out
  owner
    | .count => some (none)
    | .fwEdge => some (some .fwEdge)
    | .fwZero => some (some .fwZero)
    | .fwMasks => some (some .fwMasks)
    | .bwEdge => some (some .bwEdge)
    | .bwZero => some (some .bwZero)
    | .bwMasks => some (some .bwMasks)
    | .vector => some (some .vector)
    | .middle => some (some .middle)
    | .product => some (some .product)
    | .a => some (some .a)
    | .b => some (some .b)
    | .c => some (some .c)
    | .reader => some (some .reader)
    | .zero => some (some .zero)
    | .out => some (some .out)
    | _ => none
  own := by rintro (_|j)
            · rfl
            · cases j <;> rfl
  unique := by
    rintro j (_|i) h
    · cases j <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

theorem orient_bank (v : Layout) (e f : L) :
    orient.put (bank v) (Orient.setup e f) =
      bank {v with fwEdge := e, bwEdge := f, product := [], out := []} := by
  funext i; cases i <;> rfl

theorem rowZero_bank (v : Layout) (s x y : L) :
    rowZero.put (bank v) (Zero.store s x y [] []) =
      bank {v with fwZero := s, a := x, b := y, product := [], out := []} := by
  funext i; cases i <;> rfl

theorem colZero_bank (v : Layout) (s x y : L) :
    colZero.put (bank v) (Zero.store s x y [] []) =
      bank {v with bwZero := s, c := x, middle := y, product := [], out := []} := by
  funext i; cases i <;> rfl

theorem rowMask_bank (v : Layout) (s f z : L) :
    rowMask.put (bank v) (MaskPrepare.setup s f z) =
      bank {v with dRaw := s, literal := f, fwMasks := z, a := [], b := [], c := [], middle := [], product := [], out := [], temp := []} := by
  funext i; cases i <;> rfl

theorem colMask_bank (v : Layout) (s f z : L) :
    colMask.put (bank v) (MaskPrepare.setup s f z) =
      bank {v with eRaw := s, literal := f, bwMasks := z, a := [], b := [], c := [], middle := [], product := [], out := [], temp := []} := by
  funext i; cases i <;> rfl

theorem obsMask_bank (v : Layout) (s f z : L) :
    obsMask.put (bank v) (MaskPrepare.setup s f z) =
      bank {v with uRaw := s, literal := f, reader := z, a := [], b := [], c := [], middle := [], product := [], out := [], temp := []} := by
  funext i; cases i <;> rfl

def placed (v : Layout) (p : Sample.Prepared) (x y : L) : Layout :=
  {v with fwEdge := p.table.fe, fwZero := p.table.fz, fwMasks := p.table.fd, bwEdge := p.table.be, bwZero := p.table.bz, bwMasks := p.table.bd, vector := x, reader := p.masks, zero := p.zero, count := y, middle := [], product := [], a := [], b := [], c := [], out := []}

theorem observe_bank (v : Layout) (p : Sample.Prepared) (x y : L) :
    observer.put (bank v) (Observe.setup p x y) = bank (placed v p x y) := by
  funext i; cases i <;> rfl

end BitTape.Site
#print axioms BitTape.Site.observe_bank
