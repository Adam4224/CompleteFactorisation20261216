module

public import BitTapeSiteHeaders
public import BitTapeTemplateFanout
public import BitTapeValidatePrep
public import BitTapeMove

@[expose] public section

/-! The template fields are written directly into the Site layout. The
remaining input fields are retained throughout preparation. -/
namespace BitTape.Template

inductive Extra where
  | m
  | n
  | w
  | k
  | index
  | bitZero
  | query
  | packetKey
  | indexWork
  deriving DecidableEq

instance : Fintype Extra where
  elems := {.m,.n,.w,.k,.index,.bitZero,.query,.packetKey,.indexWork}
  complete i := by cases i <;> simp

abbrev Stack := Site.Stack ⊕ Extra
abbrev L := List Cell

structure Layout where
  site : Site.Layout
  m : L
  n : L
  w : L
  k : L
  index : L
  bitZero : L := []
  query : L := []
  packetKey : L := []
  indexWork : L := []

def bank (d : Layout) : Store Stack Cell
  | .inl i => Site.bank d.site i
  | .inr .m => d.m
  | .inr .n => d.n
  | .inr .w => d.w
  | .inr .k => d.k
  | .inr .index => d.index
  | .inr .bitZero => d.bitZero
  | .inr .query => d.query
  | .inr .packetKey => d.packetKey
  | .inr .indexWork => d.indexWork

def clearTemplates (v : Site.Layout) : Site.Layout :=
  {v with fwZero := [],bwZero := [],a := [],b := [],c := [],middle := [],zero := [],count := []}

def tallies (v : Site.Layout) (m n w k i : ℕ) : Layout :=
  {site := v,m := List.replicate m .mark,n := List.replicate n .mark,
    w := List.replicate w .mark,k := List.replicate k .mark,index := bits (low i w)}

def initial (v : Site.Layout) (m n w k i : ℕ) : Store Stack Cell :=
  bank (tallies (clearTemplates v) m n w k i)

def sitePrepared (v : Site.Layout) (m n w k : ℕ) : Site.Layout :=
  {Site.marked v w k m n with zero := Dot.blank k,count := Sample.counter (2*m)}

def prepared (v : Site.Layout) (m n w k i : ℕ) : Store Stack Cell :=
  bank {tallies (sitePrepared v m n w k) m n w k i with
    bitZero := Pass.zeroRows w 1 n,query := Merge.support w [(i,0)],packetKey := bits (List.replicate w false)}

def rowLink : Link Fanout.Stack Stack where
  toSlot
    | .src => some (.inr .m)
    | .first => some (.inl .fwZero)
    | .second => some (.inl .count)
    | _ => none
  fromSlot
    | .inr .m => some .src
    | .inl .fwZero => some .first
    | .inl .count => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def colLink : Link Fanout.Stack Stack where
  toSlot
    | .src => some (.inr .n)
    | .first => some (.inl .bwZero)
    | .second => some (.inr .bitZero)
    | _ => none
  fromSlot
    | .inr .n => some .src
    | .inl .bwZero => some .first
    | .inr .bitZero => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def keyLink : Link Fanout.Stack Stack where
  toSlot
    | .src => some (.inr .w)
    | .first => some (.inl .a)
    | .second => some (.inl .c)
    | .third => some (.inr .packetKey)
    | _ => none
  fromSlot
    | .inr .w => some .src
    | .inl .a => some .first
    | .inl .c => some .second
    | .inr .packetKey => some .third
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def coeffLink : Link Fanout.Stack Stack where
  toSlot
    | .src => some (.inr .k)
    | .first => some (.inl .b)
    | .second => some (.inl .middle)
    | .third => some (.inl .zero)
    | _ => none
  fromSlot
    | .inr .k => some .src
    | .inl .b => some .first
    | .inl .middle => some .second
    | .inl .zero => some .third
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def prepLink : Link Validate.Prep.Stack Stack where
  toSlot
    | none => some (.inr .bitZero)
    | some .index => some (.inr .indexWork)
    | some .query => some (.inr .query)
    | _ => none
  fromSlot
    | .inr .bitZero => some none
    | .inr .indexWork => some (some .index)
    | .inr .query => some (some .query)
    | _ => none
  forward := by
    rintro (_|i) j h
    · cases h; rfl
    · cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

end BitTape.Template
