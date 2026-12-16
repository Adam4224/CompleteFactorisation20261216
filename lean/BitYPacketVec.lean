module

public import BitYSparseWord
public import BitYPacketWord
public import BitYPacketFee

@[expose] public section

/-! Build a vector in source order. The result shares the suffix and
the proof charges one packed word and two counters per entry. -/
namespace BitYPacket
open BitXCode BitYCost BitYSparseCode BitYSparseCore
open BitSparsePacketReadClock (word)
open BitSparsePackedInput (vec Words)
open BitSparsePackedPacket (vector Buffer)
set_option maxHeartbeats 3100000
set_option maxRecDepth 21000

def args (w n i : ℕ) (xs : List Bool) :=
  T.pair (num w) (.pair (num n) (.pair (num i) (.bits xs)))

def addEntry : T :=
  let orig := BitXCode.index 2
  let digits := T.fst (.fst (BitXCode.index 1))
  let packed := T.app (.lam packBody) (.mk (.fst orig) digits)
  .mk (.mk (.mk (.fst (.snd (.snd orig))) packed) (.fst .arg)) (.snd .arg)

def onward : T :=
  let orig := BitXCode.index 1
  let tail := T.snd (.fst .arg)
  .app (.lam addEntry) (.app (.snd .outer) (.mk (.fst orig)
    (.mk (.app predCode (.fst (.snd orig))) (.mk (inc (.fst (.snd (.snd orig)))) tail))))

def vecBody : T := .branch (.fst (.snd .arg))
  (.mk (.literal .nil) (.snd (.snd (.snd .arg))))
  (.app (.lam onward) (read (.fst .arg) (.snd (.snd (.snd .arg)))))

def per (w B : ℕ) := BitYCoin.price w + packPrice w + 2*tick B + 110
def total (w n B : ℕ) := n*per w B+15

theorem build (w n i B : ℕ) (hi : i+n ≤ B) (bits : List Bool) (len : n*w ≤ bits.length) (ρ : T) :
    ∃ (l : Words w) (t : List Bool) (y : T),
      vec w n i bits = (some (l,t),vecFee w n) ∧ n*w+t.length = bits.length ∧
      Within vecBody (push (args w n i bits) vecBody ρ) (.pair y (.bits t)) (total w n B) ∧
      RWords w l y := by
  induction n generalizing i bits with
  | zero =>
    refine ⟨[],bits,.nil,by simp [vec,vecFee],by simp,?_,rfl⟩
    exact (Within.no Within.arg.right.left
      (Within.literal.mk Within.arg.right.right.right)).mono (by simp [total])
  | succ n ih =>
    rw [Nat.succ_mul] at len
    obtain ⟨a,xs,hx,lx⟩ := enough w bits (by omega)
    obtain ⟨l,t,y,hv,lt,ev,rv⟩ := ih (i+1) (by omega) xs (by omega)
    let cap := push (args w (n+1) i bits) vecBody ρ
    let first := T.pair (.pair (BitYCoin.digits w a) (.bits xs)) .nil
    let inner := push first onward cap
    let ret := push (.pair y (.bits t)) addEntry inner
    have arg : Within .arg cap (args w (n+1) i bits) 2 := Within.arg
    have head := prefixCost arg.left arg.right.right.right
    rw [hx] at head
    have orig := idx 1 (args w (n+1) i bits) (env:=inner) rfl
    have old := idx 2 (args w (n+1) i bits) (env:=ret) rfl
    have digits := idx 1 first (env:=ret) rfl
    have prev := predB orig.right.left (by omega : n+1 ≤ B)
    have next := inc_eval orig.right.right.left (by omega : i+1 ≤ B)
    have recd := Within.app (Within.outer (x:=first) (f:=onward) (ρ:=cap)).right
      (orig.left.mk (prev.mk (next.mk Within.arg.left.right))) ev
    obtain ⟨z,ez,hz⟩ := pack w a ret
    have current := Within.app .lam (old.left.mk digits.left.left) ez
    have tail : Within .arg ret (.pair y (.bits t)) 2 := .arg
    have save := ((old.right.right.left.mk current).mk tail.left).mk tail.right
    refine ⟨(i,(BitSparsePackedInput.packed w a).value)::l,t,.pair (.pair (num i) z) y,
      ?_,by rw [Nat.succ_mul]; omega,?_,⟨_,_,rfl,⟨_,_,rfl,rfl,hz⟩,rv⟩⟩
    · simp only [vec,hx,hv,pack_fee,Option.map_some,vecFee,Nat.succ_mul]
      congr 1
      omega
    · exact (Within.positive arg.right.left (Nat.succ_pos n)
        (Within.app .lam head (Within.app .lam recd save))).mono
        (by unfold total; rw [Nat.add_mul n 1,one_mul]; unfold per; omega)

def buffer (w n bits : T) :=
  T.app (.lam vecBody) (.mk w (.mk n (.mk (.literal (num 0)) bits)))

theorem buffer_count {w n : ℕ} {bits : List Bool} (h : n*w ≤ bits.length)
    {p q r ρ : T} {i j k : ℕ} (ew : Within p ρ (num w) i)
    (en : Within q ρ (num n) j) (eb : Within r ρ (.bits bits) k) :
    ∃ (b : Buffer w n) (t : List Bool) (y : T),
      vector w n bits = (some (b,t),vecFee w n) ∧ n*w+t.length = bits.length ∧
      Within (buffer p q r) ρ (.pair y (.bits t)) (i+j+k+total w n n+7) ∧
      RBuffer w n b (.pair y .nil) := by
  obtain ⟨l,t,y,hv,len,ev,rv⟩ := build w n 0 n (by omega) bits h ρ
  have hit : (vec w n 0 bits).1 = some (l,t) := congrArg Prod.fst hv
  refine ⟨⟨l,BitSparsePackedInput.vec_length hit⟩,t,y,?_,len,?_,rv,rfl,trivial⟩
  · simp only [vector]
    split
    next h => cases h.symm.trans hit
    next a tail eq =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans hit))
      simp only [hv]
  · exact (Within.app .lam (ew.mk (en.mk (Within.literal.mk eb))) ev).mono (by omega)

end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.build
