module

public import BitTapePackAssemble
public import BitTapePackInterface
public import BitTapePackOnce
public import BitTapePackQueueData

@[expose] public section

/-! Stable execution interfaces for joining the retained logs to
public pivot generation and then to the installed solver. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYBackend (Final)
open BitPrivateInitializedSlot (raw)
open LateAuxiliarySchedule (base)
open Filter
noncomputable section
variable {k N M : ℕ} {z : Final k N} {ctx : T}


namespace Demand
def Spec (P : Block Once.Port) (cost : ℕ→ℕ→ℕ) : Prop :=
  ∀ {k N M : ℕ} (S : BitAuxiliaryNumberSchedule.Schedule)
    (rs : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)),
      (∀ r∈rs,width (privateTree r) ≤ M) → S.base.size ≤ M →
      P.Exec (Once.bank (Compact.bin S.base) (retained rs))
        (Once.bank (batch num (BitPublicPivotDebit.needed (k:=k) (N:=N) S rs)) (retained rs))
        (cost M rs.length)
def Costs (cost : ℕ→ℕ→ℕ) : Prop :=
  ∀ {X : ℕ→Type} {a : ℝ} {m n : Cost X}, Rate 0 m → Rate a n →
    Rate a (fun N x=>cost (m N x) (n N x))
def Mono (cost : ℕ→ℕ→ℕ) : Prop := ∀ M, Monotone (cost M)
end Demand

abbrev Price := ∀ {k : ℕ}, ℕ→(N : ℕ)→Final k N→ℕ
def Spec (P : Block Wide) (cost : Price) : Prop :=
  ∀ {k : ℕ}, 15≤k → ∀ᶠ N : ℕ in atTop,
    ∀ (z : Final k N) (ctx : T) (M : ℕ), Valid z ctx M →
      P.Exec (initial z ctx) (output z) (cost M N z)
def Costs (cost : Price) : Prop :=
  ∀ {k : ℕ}, 15≤k → ∀ {m : Cost (Final k)}, Rate 0 m →
    Rate (2*base k) (fun N z=>cost (m N z) N z)

end
end BitTape.Packing
#print axioms BitTape.Packing.Demand.Spec
#print axioms BitTape.Packing.Spec
