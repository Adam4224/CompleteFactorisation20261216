module

public import BitYLocalPaid
public import BitYLastKernel
public import BitTapeTreeRead

@[expose] public section

/-! A standalone invocation of the exact installed class sampler.
It depends on two retained binary operands and the supplied local word. -/
noncomputable section
namespace BitTape.Private.DrawCode
open BitXCode BitYCost
open BitYCarried (insideFee coinFee choiceFee entryFee kernelFee)
open BitYLast.Private (boxFee drawPrice fourFee)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open KalaiBinaryClassCursor (accepted)
open BitYBackend (Rate)
open Filter
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

def limits (k N : ℕ) := drawLimits N (raw k N)
def header (k N : ℕ) := T.pair (num N) (num (raw k N))
def cursor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) := accepted rh grh N (limits k N)

def body : T :=
  (BitYClassRetry.mount (.fst (.fst .arg))
    ((BitYPrivate.drawLimitsCode.app (.fst (.fst .arg))).app (.snd (.fst .arg)))).app (.snd .arg)

def code : T := .pair body .nil

def roots (k N : ℕ) := fourFee N (BitYLocal.setupFee N (limits k N))
  (BitYExact.cost N (limits k N))
  (BitYPick.price N (limits k N) (BitYLocal.selectFee N)) (BitYFilter.price N)

def onePrice (k N : ℕ) := boxFee k N (roots k N)+BitYClassProposal.cost N (limits k N)

def visits (k N : ℕ) := BitYClassRetry.prep N (raw k N) (onePrice k N) + drawPrice k N (roots k N)+20

theorem root_law {k N : ℕ} (odd : Odd N) : BitYCarried.Inside N (limits k N) (roots k N) :=
  BitYCarried.prepared (BitYLocal.prepare_paid odd (limits k N))
    (BitYCarried.coin (BitYExact.exact_run N (limits k N))
      (BitYCarried.choice (BitYPick.paid N (limits k N) (BitYLocal.selectFee N)) (BitYFilter.paid N)))

theorem counted {k N : ℕ} (odd : Odd N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (w : List Bool) :
    ∃ z, Call code (.pair (header k N) (.bits w)) z (visits k N) ∧
      BitYClassRetry.Result (cursor rh grh k N w) z := by
  let ρ := TreeIO.frame body (.pair (header k N) (.bits w)) .nil
  have h := BitYCarried.kernel (BitYCarried.guard (root_law (k:=k) odd))
  have boxes := BitYClassBox.kernel_paid rh grh h ρ
  have attempts := BitYClassProposal.attempts boxes
  have n : Within (.fst (.fst .arg)) ρ (num N) 4 := Within.arg.left.left
  have f : Within (.snd (.fst .arg)) ρ (num (raw k N)) 4 := Within.arg.left.right
  obtain ⟨F,load,go⟩ := BitYClassRetry.prepare rh grh n f attempts
  obtain ⟨z,run,result⟩ := go w
  have p := run.run load (Within.arg.right (ρ:=ρ))
  refine ⟨z,Call.body (p.mono ?_),result⟩
  unfold visits drawPrice onePrice boxFee limits
  omega

theorem roots_rate {X : ℕ→Type} (k : ℕ) : Rate (X:=X) 0 (fun N _ => roots k N) :=
  BitYLast.Private.four_rate (BitYLocal.price_rate k) (BitYExact.cost_rate k)
    (BitYPick.price_rate k BitYLocal.selectFee_rate) BitYFilter.price_rate

theorem one_rate {X : ℕ→Type} (k : ℕ) : Rate (X:=X) 0 (fun N _ => onePrice k N) :=
  ((BitYLast.Private.box_rate k (roots_rate k)).add (BitYClassProposal.cost_rate k))

theorem visits_rate {X : ℕ→Type} (k : ℕ) : Rate (X:=X) 0 (fun N _ => visits k N) := by
  have c := Rate.c (X:=X)
  have n := Rate.bits (X:=X)
  have width := BitYPrivate.raw_width_rate (X:=X) k
  have cap := (BitYPrivate.raw_draw_outer_rate (X:=X) k).size
  have limits := ((n.add width).add (c 2)).pow (BitYSeed.exp BitYPrivate.draw_limits_fast)
  have p := (((limits.add (one_rate k)).add ((c 30).left cap)).add (c 950))
  exact ((p.add (BitYLast.Private.draw_rate k (roots_rate k))).add (c 20))

end BitTape.Private.DrawCode
#print axioms BitTape.Private.DrawCode.counted
