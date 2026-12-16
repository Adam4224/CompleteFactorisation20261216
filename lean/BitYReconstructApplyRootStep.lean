module

public import BitYReconstructHorner
public import BitYReconstructModMeter
public import BitYScalarCompare

@[expose] public section

/-! After both guards succeed, the proposed root can still be absent.
On a present root the evaluated value, derivative inverse and second
inverse are each computed once. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYFeasible
open BitYPre (mod_mul_counted residueBasicCost)
open BitYScalar (optionTree)
open BitPublicOrderClock (Run)
open BitPublicModularClock (unitTicks inverseRun evaluateRun)
open LiteralPublicOrder (Word)
open MainInternalChildLoop (Outcome)
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
variable {A n B i j k l u v : ℕ} {m delta den : ZMod n} {recovery : Run (Option Word)}
variable {M N P D V X ρ : T}

def applyRoot (A : ℕ) (m delta den : ZMod n) (recovery : Run (Option Word)) : Run (Outcome n (ZMod n)) :=
  match recovery.1 with
  | none => (.failed,recovery.2)
  | some a =>
    let z := evaluateRun A m a
    let di := inverseRun A delta
    let vi := inverseRun A den
    (.row (z.1*di.1*vi.1),recovery.2+z.2+di.2+vi.2+2*unitTicks A n)

theorem applyRoot_le (A : ℕ) (m delta den : ZMod n) (recovery : Run (Option Word)) :
    recovery.2 ≤ (applyRoot A m delta den recovery).2 := by
  unfold applyRoot
  cases recovery.1 <;> dsimp only <;> omega

namespace ApplyRoot
def finish :=
  let N := T.arg.fst
  let a := T.arg.snd.fst
  let d := T.arg.snd.snd.fst
  let e := T.arg.snd.snd.snd.fst
  let c := T.arg.snd.snd.snd.snd
  let z := timesMod N (timesMod N a.fst d.fst) e.fst
  let debit := plus (plus (plus (plus c.fst a.snd) d.snd) e.snd) (plus c.snd c.snd)
  ((T.tag 1).literal.mk (z.mk T.nil.literal)).mk debit

def packet (z d e : Run (ZMod n)) (s t : ℕ) :=
  (num n).pair ((runTree (residue n) z).pair ((runTree (residue n) d).pair
    ((runTree (residue n) e).pair ((num s).pair (num t)))))

theorem finish_run {z d e : Run (ZMod n)} {s t : ℕ}
    (pos : 0<n) (fit : (s+z.2+d.2+e.2+2*t).size ≤ B) (ρ : T) :
    Within finish (push (packet z d e s t) finish ρ)
      (runTree (outcomeTree (residue n) (n:=n)) (.row (z.1*d.1*e.1),s+z.2+d.2+e.2+2*t))
      (2*residueBasicCost n.size+400*B+340) := by
  have arg := Within.arg (x:=packet z d e s t) (f:=.pair finish ρ)
  have a := arg.right.left
  have b := arg.right.right.left
  have c := arg.right.right.right.left
  have r := arg.right.right.right.right
  have out := mod_mul_counted pos arg.left (mod_mul_counted pos arg.left a.left b.left) c.left
  have sm {q : ℕ} (h : q≤s+z.2+d.2+e.2+2*t) : q.size ≤ B := (Nat.size_le_size h).trans fit
  have x := plus_small r.left a.right (sm (by omega)) (sm (by omega))
  have y := plus_small x b.right (sm (by omega)) (sm (by omega))
  have l := plus_small y c.right (sm (by omega)) (sm (by omega))
  have q := plus_small r.right r.right (sm (by omega)) (sm (by omega))
  have fee := plus_small l q (sm (by omega)) (sm (by omega))
  rw [two_mul]
  exact (Within.mk (Within.mk .literal (Within.mk out .literal)) fee).mono (by omega)
end ApplyRoot
end BitYReconstruct
#print axioms BitYReconstruct.ApplyRoot.finish_run
