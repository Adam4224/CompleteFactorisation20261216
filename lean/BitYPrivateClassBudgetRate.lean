module

public import BitYPrivateInitRate

@[expose] public section

/-! The numerical budgets inside a private draw are small themselves.
The alphabet may be large, but the budgets depend on its binary width. -/
noncomputable section
namespace BitYPrivate

open Filter BitYBackend
open BitPrivateCachedOutput (drawLimits)
open BitPrivateInitializedSlot (raw)
open FairKalaiRelativeAtoms (visits blocks repetitions)
open FairKalaiPolynomialPrecision (blockLength)
open BoundedClassVector (precisionBits)
open KalaiOuterAcceptance (scale)

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {X : ℕ→Type}

private theorem class_alphabet_width : Rate (X := X) 0 (fun N _ => (2^(scale N+1) : ℕ).size) := by
  simpa only [Nat.size_pow,Nat.add_assoc] using (class_scale_rate (X := X)).add (Rate.c 2)

theorem draw_trial_rate {fuel : Cost X} (f : Rate 0 (fun N x => (fuel N x).size)) :
    Rate 0 (fun N x => (drawLimits N (fuel N x)).trials) := class_precision_rate f

theorem draw_chain_rate {fuel : Cost X} (f : Rate 0 (fun N x => (fuel N x).size)) :
    Rate 0 (fun N x => (drawLimits N (fuel N x)).chain) := by
  have size := class_alphabet_width (X := X)
  exact ((size.add size).add (class_precision_rate f)).left ((Rate.c 2).left ((Rate.c 2).add size))

theorem draw_block_rate {fuel : Cost X} (f : Rate 0 (fun N x => (fuel N x).size)) :
    Rate 0 (fun N x => (drawLimits N (fuel N x)).blocks) :=
  ((draw_chain_rate f).add (Rate.c 1)).size.add (class_precision_rate f)

theorem draw_inner_rate {fuel : Cost X} (f : Rate 0 (fun N x => (fuel N x).size)) :
    Rate 0 (fun N x => (drawLimits N (fuel N x)).inner) :=
  ((Rate.c 4).left ((class_precision_rate f).add (Rate.c 1))).left ((class_scale_rate.add (Rate.c 2)).pow 4)

theorem raw_draw_chain_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => (drawLimits N (raw k N)).chain) :=
  draw_chain_rate (raw_width_rate k)

theorem raw_draw_inner_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => (drawLimits N (raw k N)).inner) :=
  draw_inner_rate (raw_width_rate k)

theorem raw_draw_trial_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => (drawLimits N (raw k N)).trials) :=
  draw_trial_rate (raw_width_rate k)

theorem raw_draw_block_rate (k : ℕ) : Rate (X := X) 0 (fun N _ => (drawLimits N (raw k N)).blocks) :=
  draw_block_rate (raw_width_rate k)

theorem raw_draw_budget_rate (k : ℕ) : Rate (X := X) 0 (fun N _ =>
    let L := drawLimits N (raw k N)
    L.blocks+L.chain+L.inner+L.trials+L.outer) := by
  have width := raw_width_rate (X := X) k
  exact ((((draw_block_rate width).add (draw_chain_rate width)).add (draw_inner_rate width)).add
    (draw_trial_rate width)).add (raw_draw_outer_rate k)

end BitYPrivate
