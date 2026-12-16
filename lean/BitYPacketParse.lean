module

public import BitYPacketVec

@[expose] public section

/-! On a full front the second reader has no failing branch. The four
vectors are read left-to-right. Any ambient suffix remains untouched. -/
namespace BitYPacket
open BitXCode BitYCost BitYSparseCode BitYSparseCore
open BitSparsePackedPacket (Packet)
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

def count (j m c w : ℕ) := j+(3*m+c)*w
def source (j m c w : ℕ) (bits : List Bool) := T.pair (.pair (num j) (num w))
  (.pair (.pair (num m) (num c)) (.bits bits))

def bufAt (i : ℕ) := T.mk (.fst (BitXCode.index i)) (.literal .nil)
def decoder := T.app (.lam BitYCoin.decodeLoop) (.mk .arg (.literal .nil))

def collect := T.mk (.app (.lam decoder) (.fst (.fst (BitXCode.index 4))))
  (.mk (bufAt 3) (.mk (bufAt 2) (.mk (bufAt 1) (.mk (bufAt 0) (.literal .nil)))))

def seg (i : ℕ) (n bits : T) := buffer (.snd (.fst (BitXCode.index i))) n bits
def rows (i : ℕ) := T.fst (.fst (.snd (BitXCode.index i)))

def fourth := T.app (.lam collect) (seg 4 (rows 4) (.snd .arg))
def third := T.app (.lam fourth) (seg 3 (rows 3) (.snd .arg))
def second := T.app (.lam third) (seg 2 (.snd (.fst (.snd (BitXCode.index 2)))) (.snd .arg))
def first := T.app (.lam second) (seg 1 (rows 1) (.snd (.fst .arg)))
def parse := T.app (.lam first) (read (.fst (.fst .arg)) (.snd (.snd .arg)))

def parsePrice (j m c w : ℕ) :=
  BitYCoin.price j+30*j+3*total w m m+total w c c+380

theorem parsed (j m c w : ℕ) (bits : List Bool) (len : count j m c w = bits.length) (ρ : T) :
    ∃ (p : Packet m c w) (t : List Bool) (y : T),
      BitSparsePackedPacket.read j m c w bits = (some (p,t),packetFee j m c w) ∧
      Within parse (push (source j m c w bits) parse ρ) y (parsePrice j m c w) ∧
      RPacket m c w p y := by
  unfold count at len
  rw [Nat.add_mul,Nat.mul_assoc] at len
  let z := source j m c w bits
  let t0 := push z parse ρ
  have init : Within .arg t0 (source j m c w bits) 2 := .arg
  obtain ⟨a,r,h0,l0⟩ := enough j bits (by omega)
  have e0 := prefixCost init.left.left init.right.right
  rw [h0] at e0
  let v0 := T.pair (.pair (BitYCoin.digits j a) (.bits r)) .nil
  let t1 := push v0 first t0
  have f1 := idx 1 z (env:=t1) rfl
  have a1 : Within .arg t1 v0 2 := .arg
  obtain ⟨b,s,u,h1,l1,e1,p1⟩ := buffer_count (by omega : m*w ≤ r.length)
    f1.left.right f1.right.left.left a1.left.right
  let v1 := T.pair u (.bits s)
  let t2 := push v1 second t1
  have f2 := idx 2 z (env:=t2) rfl
  have a2 : Within .arg t2 v1 2 := .arg
  obtain ⟨d,t,v,h2,l2,e2,p2⟩ := buffer_count (by omega : c*w ≤ s.length)
    f2.left.right f2.right.left.right a2.right
  let v2 := T.pair v (.bits t)
  let t3 := push v2 third t2
  have f3 := idx 3 z (env:=t3) rfl
  have a3 : Within .arg t3 v2 2 := .arg
  obtain ⟨x,h,g,h3,l3,e3,p3⟩ := buffer_count (by omega : m*w ≤ t.length)
    f3.left.right f3.right.left.left a3.right
  let v3 := T.pair g (.bits h)
  let t4 := push v3 fourth t3
  have f4 := idx 4 z (env:=t4) rfl
  have a4 : Within .arg t4 v3 2 := .arg
  obtain ⟨y,o,k,h4,l4,e4,p4⟩ := buffer_count (by omega : m*w ≤ h.length)
    f4.left.right f4.right.left.left a4.right
  let v4 := T.pair k (.bits o)
  let t5 := push v4 collect t4
  have mark := Within.app .lam (idx 4 v0 (env:=t5) rfl).left.left
    (BitYCoin.decode_count j a (.pair decoder t5))
  have col1 := (idx 3 v1 (env:=t5) rfl).left.mk (Within.literal (y:=.nil))
  have col2 := (idx 2 v2 (env:=t5) rfl).left.mk (Within.literal (y:=.nil))
  have col3 := (idx 1 v3 (env:=t5) rfl).left.mk (Within.literal (y:=.nil))
  have col4 := (idx 0 v4 (env:=t5) rfl).left.mk (Within.literal (y:=.nil))
  have done := mark.mk (col1.mk (col2.mk (col3.mk (col4.mk (Within.literal (y:=.nil))))))
  let z0 := T.pair (num (KalaiExactCoin.value j a)) (.pair (.pair u .nil)
    (.pair (.pair v .nil) (.pair (.pair g .nil) (.pair (.pair k .nil) .nil))))
  refine ⟨⟨KalaiExactCoin.value j a,b,d,x,y⟩,o,z0,?_,?_,rfl,p1,p2,p3,p4,trivial⟩
  · simp only [BitSparsePackedPacket.read,BitSparsePacketReadClock.bind,h0,h1,h2,h3,h4,packetFee]
  · exact (Within.app .lam e0 (Within.app .lam e1 (Within.app .lam e2
      (Within.app .lam e3 (Within.app .lam e4 done))))).mono
        (by unfold parsePrice; omega)

end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.parsed
