module

public import BitYLastDecision

@[expose] public section

/-! The literal first debit visits both row lists and the dense payload.
The expressions compute a binary count even when runRows fails. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (Response RPivots)
open BitYBackend (Rate Cost Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)

variable {k N : ℕ}

open BitYPre (add_apply mul_apply)
open BitYSetup (get)
open LiteralSelectedRows (absolute)


variable {x y t ρ : T}

def tallyFee (a b : ℕ) :=
  measure a + measure b + 15*a.size + 64*b.size + 15*(a+b).size + 500

theorem tally {r : NativePhysicalPrepared.Returned (raw k N)} {p : NativeObservedArchive.PivotRows N.size}
    (a : RRows (raw k N) r x) (b : RPivots N.size p y) (q : get ρ 6=.pair x (.pair y t)) :
    Within rowCount ρ (num (r.length+p.length+1)) (tallyFee r.length p.length) := by
  have arg := idx 6 _ (env:=ρ) q
  have l : Within ((index 0).fst.lam.app (index 6)) ρ x 19 := Within.app .lam arg Within.arg.left
  have rgt : Within ((index 0).snd.fst.lam.app (index 6)) ρ y 20 := Within.app .lam arg Within.arg.right.left
  have m := Within.app Within.lam l (size_run a ρ)
  have n := Within.app Within.lam rgt (size_run b ρ)
  have c := add_apply (add_apply m n) (Within.literal (y:=num 1))
  exact c.mono (by unfold tallyFee; rw [show Nat.size 1=1 by decide]; omega)

def amount (n l : ℕ) := 64*(0+1)*(n+l+1)

def firstFee (n l : ℕ) := measure l + 15*n.size + 64*l.size + 15*(n+l).size +
  448*(n+l+1).size + 3000

theorem initial {ps : List (ℕ×ZMod 2)} {n : ℕ}
    (r : RL (RP RN (RZ 2)) ps x) (q : get ρ 3=x) (p : get ρ 8=num 0) (m : get ρ 0=num n) :
    Within firstCost ρ (num (amount n ps.length)) (firstFee n ps.length) := by
  have a := Within.app Within.lam (idx 3 _ (env:=ρ) q) (size_run r ρ)
  have b := add_apply (add_apply (idx 0 _ (env:=ρ) m) a) (Within.literal (y:=num 1))
  have c := mul_apply (Within.literal (y:=num 64)) (add_apply (idx 8 _ (env:=ρ) p)
    (Within.literal (y:=num 1)))
  exact (mul_apply c b).mono (by
    unfold firstFee
    rw [show Nat.size 64=7 from by decide,show Nat.size 1=1 from by decide,
      show Nat.size 0=0 from by decide]
    omega)

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.initial
