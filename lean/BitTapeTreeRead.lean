module

public import BitTapeNatTrim
public import BitYCost

@[expose] public section

/-! A one-bit tree code. A leaf is 1. A branch is 0 followed by its
two child words. Every complete word ends in 1, so it is also a
canonical nonzero little-endian natural. -/
namespace BitTape.TreeIO
open BitXCode (T num)
open BitXHeap (value encode)
open BitYCost (Call Within)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def word : T → List Bool
  | .nil => [true]
  | .pair x y => false::(word x ++ word y)
def token (x : T) := value (word x)
def width (x : T) := (word x).length

@[simp] theorem nil_width : width .nil=1 := rfl
@[simp] theorem pair_width (x y : T) : width (.pair x y)=width x+width y+1 := by
  simp [width,word]

theorem ends (x : T) : ∃ xs, word x=xs++[true] := by
  induction x with
  | nil => exact ⟨[],rfl⟩
  | pair x y _ ih =>
    obtain ⟨xs,h⟩ := ih
    exact ⟨false::(word x++xs),by simp [word,h]⟩

@[simp] theorem size (x : T) : (token x).size=width x := by
  obtain ⟨xs,h⟩ := ends x
  have lower : 2^xs.length ≤ value (xs++[true]) := by simp [BitXHeap.value_append,value]
  have g := Nat.lt_size.mpr lower
  have f := Nat.size_le.mpr (BitXHeap.value_bound (xs++[true]))
  simp only [token,width,h,List.length_append,List.length_singleton] at *
  omega

theorem encode_token (x : T) : encode (token x).size (token x)=word x := by
  rw [size]
  exact BitXHeap.encode_value _

theorem number (x : T) : num (token x)=T.bits (word x) := by rw [num,encode_token]

def join : T := .mk (.mk (.fst (.fst .outer)) (.fst .arg)) (.snd .arg)
def second : T := .app (.lam join) (.app (.snd .outer) (.snd .arg))
def parse : T :=
  .branch (.fst .arg) (.app (.lam second) (.app .self (.snd .arg)))
    (.mk (.literal .nil) (.snd .arg))

abbrev frame (body x e : T) := T.pair x (.pair body e)

theorem reads (x : T) (t : List Bool) (e : T) :
    Within parse (frame parse (.bits (word x++t)) e)
      (.pair x (.bits t)) (40*width x) := by
  induction x generalizing t with
  | nil =>
    have a : Within (.fst .arg) (frame parse (.bits (word .nil++t)) e)
        (.pair .nil .nil) 3 := Within.arg.left
    have b : Within (.snd .arg) (frame parse (.bits (word .nil++t)) e)
        (.bits t) 3 := Within.arg.right
    exact (Within.yes a (Within.mk Within.literal b)).mono (by rw [nil_width];decide)
  | pair x y ix iy =>
    let z := T.pair (.bit false) (.bits (word x++(word y++t)))
    let s := frame parse z e
    let u := frame second (.pair x (.bits (word y++t))) s
    let v := frame join (.pair y (.bits t)) u
    have a : Within (.fst .arg) s .nil 3 := Within.arg.left
    have b : Within (.app .self (.snd .arg)) s (.pair x (.bits (word y++t))) (2+3+40*width x+1) :=
      Within.app Within.self Within.arg.right (ix (word y++t))
    have c : Within (.app (.snd .outer) (.snd .arg)) u (.pair y (.bits t)) (4+3+40*width y+1) :=
      Within.app Within.outer.right Within.arg.right (iy t)
    have d : Within join v (.pair (.pair x y) (.bits t)) (5+3+1+3+1) :=
      Within.mk (i:=5+3+1) (j:=3) (Within.mk (i:=5) (j:=3) Within.outer.left.left Within.arg.left) Within.arg.right
    have f : Within second u (.pair (.pair x y) (.bits t)) _ := Within.app Within.lam c d
    rw [word,List.cons_append,List.append_assoc,pair_width]
    exact (Within.no a (Within.app Within.lam b f)).mono (by omega)

end BitTape.TreeIO
#print axioms BitTape.TreeIO.reads
