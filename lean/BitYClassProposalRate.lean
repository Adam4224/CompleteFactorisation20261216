module

public import BitYClassProposal
public import BitYClassLabelRate

@[expose] public section

/-! The preparation and label costs are uniform over entered requests. -/
namespace BitYClassProposal
open BitYBackend Filter
open KalaiClassLaw (cap)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open BitYClassLabel (root_rate setup_rate price_rate)
noncomputable section

theorem cost_rate {X : ℕ→Type} (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => cost N (drawLimits N (raw k N))) := by
  have c := Rate.c (X:=X)
  have n := Rate.bits (X:=X)
  have w : Rate (X:=X) 0 (fun N _ => (4*N).size) :=
    ((c (Nat.size 4)).add n).mono (Eventually.of_forall fun N _ => BitYArithmetic.size_mul 4 N)
  have r : Rate (X:=X) 0 (fun N _ => (cap N).size) :=
    w.mono (Eventually.of_forall fun N _ => Nat.size_le_size (Nat.sqrt_le_self _))
  have d := (((root_rate w).add (root_rate r)).add ((c 250).left n)).add ((c 30).left r)
  exact ((d.add setup_rate).add (price_rate k)).add (c 1200)
end
end BitYClassProposal
#print axioms BitYClassProposal.cost_rate
