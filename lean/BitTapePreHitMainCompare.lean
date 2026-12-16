module

public import BitTapePreHitMainLast
public import BitTapeRationalBranch

@[expose] public section

/-! Physical comparison on the actual two accumulator tapes. The
factor tape is the common return port of all successful endings. -/
noncomputable section
namespace BitTape.PreHit.Main.Joined
open BitYBackend (Call Final Rate)
open BitTape.Pick
open BitTape.Pick.Finish (m n)
open BitTape.Pick.Live (actual)
open BitTape.Rational
open BitTape.Law (seeds)
open SparseSolverField (width)
open LateAuxiliarySchedule (base)
open BitSparseCost (front canonical)
open Exact (first widthKey)
open KalaiExactCoin (Word value encode)
open LiteralSparsePacket (write)
open Filter
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 200000
variable {k N j : ℕ} {tail : List Bool}
open ReachedVerifiedFactorOutput (Factor)
open BitTape.Pick.Scalar (num)
open BitPublicFinalClock (compareRun)
open BitTape.Rational.Branch (choose choose_yes choose_no)

abbrev Mem := Store Stack Cell

def compareLink : Link Compare.Port Stack where
  toSlot
    | .left => some (.inl (.inr .product))
    | .right => some (.inr .acc)
    | .modulus => some (.inl (.inr .modulus))
    | .factor => some (.inr .factor)
    | .status => some (.inr .fail)
  fromSlot
    | .inl (.inr .product) => some .left
    | .inr .acc => some .right
    | .inl (.inr .modulus) => some .modulus
    | .inr .factor => some .factor
    | .inr .fail => some .status
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by
    rintro ((j|j)|j) i h
    · contradiction
    · cases j <;> cases h <;> rfl
    · cases j <;> cases h <;> rfl

def check := compareLink.subcall Compare.Guard.block
def limit (N : ℕ) := 512*(N.size+1)^3

theorem bound [NeZero N] (r v : ZMod N) :
    Compare.Guard.price N.size r v ≤ limit N := by
  have h := Gcd.price_bits N.size (r-v).val N (Nat.size_le_size (ZMod.val_lt (r-v)).le)
  unfold Compare.Guard.price Compare.Square.squarePrice limit
  rw [Mod.Mul.price_eq]
  unfold Compare.price Verify.price Mod.Rem.price
  split <;> ring_nf at h ⊢ <;> omega

def pair (s : Mem) (r v : ZMod N) :=
  s (.inl (.inr .product))=num N.size r.val ∧ s (.inr .acc)=num N.size v.val ∧
  s (.inl (.inr .modulus))=num N.size N ∧ s (.inr .factor)=[] ∧ s (.inr .fail)=[]

def answer (s : Mem) (d : Factor N) := s (.inr .factor)=num N.size d.val

def publish (s : Mem) (d : Factor N) : Mem
  | .inr .factor => num N.size d.val
  | .inr .fail => [.bit true]
  | i => s i

theorem checked [NeZero N] {s : Mem} {r v : ZMod N} {d : Factor N}
    (p : pair s r v) (sq : r^2=v^2) (ret : (compareRun 0 r v).1=some d) :
    check.Exec s (publish s d) (limit N) := by
  have a := Compare.Guard.exec 0 (Nat.lt_size_self N) r v
  rw [Compare.Guard.answer,ite_eq_left sq,ret] at a
  obtain ⟨left,right,numN,off,empty⟩ := p
  apply compareLink.subrun (a.mono (bound r v))
  · intro i; cases i
    · exact left.symm
    · exact right.symm
    · exact numN.symm
    · exact off.symm
    · exact empty.symm
  · intro i; cases i
    · exact left.symm
    · exact right.symm
    · exact numN.symm
    · rfl
    · rfl
  · rintro ((j|j)|j) h
    · rfl
    · rfl
    · cases j <;> first | rfl | cases h

def idle : Block Stack where
  Aux := Empty
  PC := Unit
  rule _ _ := ((),fun _=>.stay)
  start := ()
  done := ()
  stopped _ := rfl

def found (v : View Stack Cell) := (v (.inr .factor)).isSome
def unlessFound (P : Block Stack) := choose found idle P

theorem give {s : Mem} {d : Factor N} (big : 1<N) (h : answer s d) (P : Block Stack) :
    (unlessFound P).Exec s s 2 := by
  have test : found (peek s)=true := by
    unfold found peek
    rw [h]
    have ne : N.size≠0 := by
      intro e
      have t := Nat.lt_size_self N
      rw [e,pow_zero] at t
      omega
    cases eq : N.size with
    | zero => contradiction
    | succ w => rfl
  exact choose_yes (P:=idle) (D:=P) test (Runs.refl _ _)

theorem proceed {s t : Mem} {P : Block Stack} {n : ℕ}
    (empty : s (.inr .factor)=[]) (run : P.Exec s t n) : (unlessFound P).Exec s t (n+2) := by
  apply choose_no _ run
  unfold found peek
  rw [empty]
  rfl

end BitTape.PreHit.Main.Joined
#print axioms BitTape.PreHit.Main.Joined.checked
#print axioms BitTape.PreHit.Main.Joined.give
