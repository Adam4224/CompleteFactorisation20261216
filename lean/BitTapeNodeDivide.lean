module

public import BitTapePanelSample
public import BitTapeDFSNode

@[expose] public section

/-! The node caller receives a verified divisor or a prime leaf. The
same exact divider handles a leaf by taking the divisor to be zero.
The quotient and the divisor are then both the empty word. -/
namespace BitTape.Node
open BitTape.Compact (Stack bin setup)
open BitXHeap (Program Safe encode)
open NativeLiteralPrimeTest (test)
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

def args (N d : ℕ) := setup (bin N) [] [] [] (bin d) []
def pair (N d : ℕ) := setup (bin N) (bin (N/d)) [] [] (bin d) []
def keep (N d : ℕ) := setup (bin N) [] [] (bin d) (bin d) []
def both (N d : ℕ) := setup (bin N) (bin (N/d)) [] [] (bin d) (bin (test N).toNat)

def gateLink : Link Pair.Port Stack where
  toSlot
    | .x => some (.x)
    | .arg => some (.clock)
    | .first => some (.flag)
    | .second => some (.j)
  fromSlot
    | .x => some (.x)
    | .clock => some (.arg)
    | .flag => some (.first)
    | .j => some (.second)
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro t i h; cases t <;> cases h <;> rfl

def ports : Link Stack DFS.Port where
  toSlot
    | .x => some (.input)
    | .d => some (.left)
    | .j => some (.right)
    | _ => none
  fromSlot
    | .input => some (.x)
    | .left => some (.d)
    | .right => some (.j)
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro t i h; cases t <;> cases h <;> rfl


def divide := ((Block.copy (.d : Stack) .clock (by nofun)).seq
    (gateLink.subcall Pair.gate)).seq (Block.clear .flag)

def splitPrice (N d : ℕ) := 3*d.size+4+1+Pair.gatePrice N d+1+3

theorem divide_exec (N d : ℕ) :
    divide.Exec (args N d) (pair N d) (splitPrice N d) := by
  have a := Block.copy_exec (m:=args N d) (s:=keep N d) (a:=bin d) .d .clock (by nofun)
    rfl rfl rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
  rw [Compact.bin_len] at a
  have b := gateLink.subrun (Pair.gate_exec N d) (m:=keep N d) (s:=both N d)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have c := Block.clear_exec (m:=both N d) (s:=pair N d) (a:=bin (test N).toNat)
    .flag rfl rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
  rw [Compact.bin_len] at c
  exact (a.seq b).seq (c.mono (by cases test N <;> decide))

def reply (N d : ℕ) : DFS.Reply := if d=0 then none else some (d,N/d)
def fromRoot (N d : ℕ) := DFS.setup (bin N) (bin d) []
def finish := ports.subcall divide

theorem finish_exec (N d : ℕ) :
    finish.Exec (fromRoot N d) (DFS.result N (reply N d)) (splitPrice N d) := by
  apply ports.subrun (divide_exec N d)
  · intro i; cases i <;> rfl
  · by_cases e : d=0
    · subst d
      simp only [reply,ite_true,pair,Nat.div_zero]
      intro i; cases i <;> rfl
    · rw [reply,ite_eq_right e]
      intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

theorem correct (N : ℕ) {d : ℕ} (h : Safe N d) : DFS.Correct N (reply N d) := by
  obtain ⟨gt,lt,div⟩ := h
  rw [reply,ite_eq_right (show d≠0 by omega)]
  have eq := Nat.mul_div_cancel' div
  refine ⟨gt,?_,eq⟩
  by_contra! e
  have := Nat.mul_le_mul_left d e
  rw [eq] at this
  omega

end BitTape.Node
#print axioms BitTape.Node.finish_exec
