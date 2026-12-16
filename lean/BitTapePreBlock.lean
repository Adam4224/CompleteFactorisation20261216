module

public import BitTapePreSplit
public import BitTapePrePad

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

open BitTape.Compact (Stack source setup)
open BitXHeap (encode)
open BitDirectJoinedPaidAttempt (pre)
def mount : Link Port Stack where
  toSlot
    | .x => some .x
    | .packet => some .clock
    | .d => some .d
    | .flag => some .flag
  fromSlot
    | .x => some .x
    | .clock => some .packet
    | .d => some .d
    | .flag => some .flag
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def padLink : Link Bool Stack where
  toSlot
    | .false => some .x
    | .true => some .d
  fromSlot
    | .x => some .false
    | .d => some .true
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def block := (mount.drawSub splitBlock).seq (padLink.subcall PrePad.block).draw
def cost (N : ℕ) := work N+1+(5*N.size+10)
def endStore (N j f d : ℕ) := setup [] (bin j) (bin f) (TreeIO.tape (PrePrologue.payload N))
  (bits (encode N.size d)) []

theorem exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 1<N) {d : Divisor N} (win : pre rh grh N pos w=some (some d,t)) (j f : ℕ) :
    ∃ a u, Safe N a ∧ u <+: w ∧ block.Exec (source N j f) (endStore N j f a) u (cost N) := by
  obtain ⟨a,u,h,l,r⟩ := split_exec rh grh pos big win
  let m := setup (bin N) (bin j) (bin f) (TreeIO.tape (PrePrologue.payload N)) (bin a) []
  have g := mount.drawRun (m:=source N j f) (s:=m) r
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i h;cases i <;> first | rfl | cases h)
  have p := padLink.subrun (m:=m) (s:=endStore N j f a) (PrePad.exec h.2.1)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i h;cases i <;> first | rfl | cases h)
  have v := g.seq p.draw
  rw [List.append_nil] at v
  exact ⟨a,u,h,l,v⟩
end BitTape.Pre
#print axioms BitTape.Pre.exec
