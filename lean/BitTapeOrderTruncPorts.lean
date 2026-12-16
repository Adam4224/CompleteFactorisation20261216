module

public import BitTapeOrderNormalize
public import BitTapeOrderEuclidMath
public import BitTapeModDivision

@[expose] public section

/-! Shared projection on the retained numerator and positive divisor.
Both magnitude results are canonicalized using the saved numerator sign. -/
namespace BitTape.Order.Trunc
open BitTape.Order.Add (term term_length ofMag)
open BitTape.Mod

inductive Port where
  | x | y | quo | rem
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.y,.quo,.rem}
  complete i := by cases i <;> simp

def bank (x y q r : List Cell) : Store Port Cell
  | .x => x
  | .y => y
  | .quo => q
  | .rem => r

inductive Work where
  | x | y | rawQ | rawR | neg
  deriving DecidableEq

instance : Fintype Work where
  elems := {.x,.y,.rawQ,.rawR,.neg}
  complete i := by cases i <;> simp

abbrev Wide := Port ⊕ Work

structure Data where
  x : List Cell := []
  y : List Cell := []
  q : List Cell := []
  r : List Cell := []
  xx : List Cell := []
  yy : List Cell := []
  qq : List Cell := []
  rr : List Cell := []
  neg : List Cell := []

def store (m : Data) : Store Wide Cell
  | .inl i => bank m.x m.y m.q m.r i
  | .inr .x => m.xx
  | .inr .y => m.yy
  | .inr .rawQ => m.qq
  | .inr .rawR => m.rr
  | .inr .neg => m.neg

theorem fill (x y q r : List Cell) :
    store {x:=x,y:=y,q:=q,r:=r} = Block.fill Work (bank x y q r) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def divLink : Link Div.Port Wide where
  toSlot
    | .x => some (.inr .x)
    | .d => some (.inr .y)
    | .q => some (.inr .rawQ)
    | .r => some (.inr .rawR)
  fromSlot
    | .inr .x => some .x
    | .inr .y => some .d
    | .inr .rawQ => some .q
    | .inr .rawR => some .r
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def divStage := divLink.subcall Div.block

def normalizeLink (remainder : Bool) : Link Add.Port Wide where
  toSlot
    | .x => some (.inr (if remainder then .rawR else .rawQ))
    | .y => some (.inr .neg)
    | .out => some (.inl (if remainder then .rem else .quo))
  fromSlot
    | .inr .neg => some .y
    | .inr .rawQ => if remainder then none else some .x
    | .inr .rawR => if remainder then some .x else none
    | .inl .quo => if remainder then none else some .out
    | .inl .rem => if remainder then some .out else none
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> cases remainder <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases remainder <;> cases h <;> rfl

def normalize (remainder : Bool) := (normalizeLink remainder).subcall Normalize.block

def takeSign (v : View Wide Cell) : Wide → Cmd Cell
  | .inr .x | .inr .y => .pop
  | .inr .neg =>
    match v (.inr .x) with
    | some c => .push c
    | none => .stay
  | _ => .stay

def strip := Control.one takeSign

theorem sign_exec (m : Data) (p q : List Cell) (s t : Bool)
    (x : m.xx=.bit s :: p) (y : m.yy=.bit t :: q) :
    strip.Exec (store m) (store {m with xx:=p,yy:=q,neg:=.bit s :: m.neg}) 1 := by
  apply Control.exec
  rintro (i|i)
  · cases i <;> rfl
  · cases i <;> simp [takeSign,peek,store,x,y,Cmd.act]

theorem division_exec {a b u v : ℕ} (pos : 0<b) (ha : a<2^u) (hb : b<2^v) (m : Data)
    (h₀ : m.xx=bits (BitXHeap.encode u a)) (h₁ : m.yy=bits (BitXHeap.encode v b))
    (h₂ : m.qq=[]) (h₃ : m.rr=[]) :
    divStage.Exec (store m) (store {m with qq:=bits (BitXHeap.encode u (a/b)),rr:=bits (BitXHeap.encode v (a%b))})
      (Rem.price u v) := by
  have h := Div.exec_nat pos hb ha
  simp only [Pick.Scalar.num,Update.low_eq] at h
  apply divLink.subrun h
  · intro i; cases i <;> simp [Link.get,Div.bank,divLink,store,h₀,h₁,h₂,h₃]
  · intro i; cases i <;> simp [Link.get,Div.bank,divLink,store,h₀,h₁]
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

theorem norm_q {w z : ℕ} (fit : z<2^w) (m : Data) (sgn : Bool)
    (h : m.qq=bits (BitXHeap.encode w z)) (s : m.neg=[.bit sgn]) (q : m.q=[]) :
    (normalize false).Exec (store m) (store {m with q:=term (ofMag sgn z),qq:=[]}) (Normalize.price w) := by
  apply (normalizeLink false).subrun (Normalize.exec_nat fit sgn)
  · intro i; cases i <;> simp [normalizeLink,Link.get,store,bank,Add.bank,h,s,q]
  · intro i; cases i <;> simp [normalizeLink,Link.get,store,bank,Add.bank,s]
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

theorem norm_r {w z : ℕ} (fit : z<2^w) (m : Data) (sgn : Bool)
    (h : m.rr=bits (BitXHeap.encode w z)) (s : m.neg=[.bit sgn]) (r : m.r=[]) :
    (normalize true).Exec (store m) (store {m with r:=term (ofMag sgn z),rr:=[]}) (Normalize.price w) := by
  apply (normalizeLink true).subrun (Normalize.exec_nat fit sgn)
  · intro i; cases i <;> simp [normalizeLink,Link.get,store,bank,Add.bank,h,s,r]
  · intro i; cases i <;> simp [normalizeLink,Link.get,store,bank,Add.bank,s]
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

def cleanup := (Block.clear (Sum.inr Work.x : Wide)).seq
  ((Block.clear (Sum.inr Work.y : Wide)).seq (Block.clear (Sum.inr Work.neg : Wide)))

theorem cleanup_exec (m : Data) :
    cleanup.Exec (store m) (store {m with xx:=[],yy:=[],neg:=[]})
      (m.xx.length+m.yy.length+m.neg.length+8) := by
  let m₁ := {m with xx:=[]}
  let m₂ := {m₁ with yy:=[]}
  let m₃ := {m₂ with neg:=[]}
  have a : (Block.clear (Sum.inr Work.x : Wide)).Exec (store m) (store m₁) (m.xx.length+2) :=
    Block.clear_exec _ rfl rfl
      (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have b : (Block.clear (Sum.inr Work.y : Wide)).Exec (store m₁) (store m₂) (m.yy.length+2) :=
    Block.clear_exec _ rfl rfl
      (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  have c : (Block.clear (Sum.inr Work.neg : Wide)).Exec (store m₂) (store m₃) (m.neg.length+2) :=
    Block.clear_exec _ rfl rfl
      (by rintro (i|i) e <;> cases i <;> first | rfl | exact (e rfl).elim)
  exact (a.seq (b.seq c)).mono (by omega)

end BitTape.Order.Trunc
