module

public import BitTapePreTest
public import BitTapePreHitPrefix
public import BitTapeSmallDivisorDecode
public import BitTapeSeek

@[expose] public section

noncomputable section
namespace BitTape.Pre
open BitTape.Compact (bin)
open SmallFactorBranch (Divisor)
open BitXHeap (Safe)
open SmallDivisor (out)
open PreHit (packet z trials)
open BitCantorBudgetedTrial (execute)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 16384
variable {N Z i : ℕ} {w t : List Bool}

def found (n z d : ℕ) := state n z (bin d) []

theorem unroll (d : Option (Divisor N)) :
    (link.subcall SmallDivisor.decode).Exec (got N Z (BitYPre.reportedTree d) false)
      (found N Z (out d)) (5*N.size+10) :=
  link.subrun (SmallDivisor.decode_exec d) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i e;cases i <;> first | rfl | cases e)

theorem nonempty {d : ℕ} (h : d≠0) : bin d≠[] := by
  intro e
  have a := congrArg List.length e
  rw [BitTape.Compact.bin_len,List.length_nil] at a
  have := Nat.lt_size_self d
  rw [a,pow_zero] at this
  omega

def attempt := test.seq (link.subcall SmallDivisor.decode).draw
def price (n z : ℕ) := drawCost n z+1+(z+2)*Genus.unit n z+1+(5*n.size+10)

theorem attempt_exec (pos : 0<N) (big : 1<N) {b : GenusTwoCompositeDraw.Bits N}
    (h : packet N w=some (b,t)) :
    ∃ u, w=u++t ∧ attempt.Exec (ready N Z) (found N Z (out (execute N Z pos big b))) u (price N Z) := by
  obtain ⟨u,hu,rfl,read⟩ := PreHit.tuple_fixed N.size 8 h
  have c := read []
  rw [List.append_nil] at c
  have r := (test_exec (z:=Z) pos big c hu).seq (unroll (Z:=Z) (execute N Z pos big b)).draw
  rw [List.append_nil] at r
  exact ⟨u,rfl,r⟩

open SmallFactorStreamedTrials (tuple digitInput transform thenRead ret)
open KalaiExactCoin (readWord)

theorem digit_total {k : ℕ} (h : k≤w.length) : ∃ d v,digitInput k w=some (d,v) := by
  have aux (k : ℕ) (w : List Bool) (h : k≤w.length) : ∃ d v,readWord k w=some (d,v) := by
    induction k generalizing w with
    | zero => exact ⟨_,_,rfl⟩
    | succ k ih =>
      cases w with
      | nil => simp at h
      | cons a w =>
        obtain ⟨d,v,e⟩ := ih w (by simpa using h)
        simp [readWord,e]
        exact ⟨_,_,rfl⟩
  obtain ⟨d,v,e⟩ := aux k w h
  simp [digitInput,transform,thenRead,e,ret]

theorem tuple_total {k n : ℕ} (h : n*k≤w.length) :
    ∃ d v,tuple (digitInput k) n w=some (d,v) := by
  induction n generalizing w with
  | zero => exact ⟨_,_,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨d,v,e⟩ := digit_total (w:=w) (k:=k) (by omega)
    obtain ⟨u,hu,hv,_⟩ := PreHit.digit_fixed k e
    rw [hv,List.length_append] at h
    obtain ⟨a,l,r⟩ := ih (w:=v) (by omega)
    simp [tuple,thenRead,e,transform,r,ret]

end BitTape.Pre
#print axioms BitTape.Pre.attempt_exec
