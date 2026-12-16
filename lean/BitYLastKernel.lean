module

public import BitYLastInit
public import BitYCarriedChoice

@[expose] public section

/-! Reduce the sampler to its bounded local-root kernel. Every call is
on the reached modulus and the actual five limits. -/
namespace BitYLast.Private
open BitXCode BitYCost BitYResume BitYBackend Filter
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open KalaiOuterAcceptance (scale)
open BitYCarried (kernelFee)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 5300000
variable {k N K : ℕ} (q : Request k N)

def Roots (_q : Request k N) (K : ℕ) := BitYCarried.Inside N (drawLimits N (raw k N)) K

open BitYCarried (Property Prep Exact Pick Finish insideFee coinFee choiceFee)

def Four (_q : Request k N) (A B C D : ℕ) :=
  let L := drawLimits N (raw k N)
  ∃ P : Property N, Prep N L P A ∧ Exact N L B ∧ Pick N L P C ∧ Finish N D

def fourFee (N A B C D : ℕ) := insideFee A (coinFee N B (choiceFee N C D))

theorem inside {A B C D : ℕ} (h : Four q A B C D) : Roots q (fourFee N A B C D) := by
  obtain ⟨_,a,b,c,d⟩ := h
  exact BitYCarried.prepared a (BitYCarried.coin b (BitYCarried.choice c d))

theorem four_rate {X : ℕ→Type} {f g h p : Cost X} (u : Rate 0 f) (v : Rate 0 g)
    (w : Rate 0 h) (t : Rate 0 p) :
    Rate 0 (fun N x => fourFee N (f N x) (g N x) (h N x) (p N x)) :=
  BitYCarried.insideFee_rate u (BitYCarried.coinFee_rate v (BitYCarried.choiceFee_rate w t))

def boxFee (k N K : ℕ) :=
  BitYClassBox.charged N (drawLimits N (raw k N)) (kernelFee N (BitYCarried.entryFee N K))

theorem box_rate {X : ℕ→Type} {a : ℝ} {f : Cost X} (k : ℕ) (r : Rate a f) :
    Rate a (fun N x=>boxFee k N (f N x)) := by
  have p := BitYRetainProduct.productFee_rate
    ((BitYPrivate.class_scale_rate (X:=X)).add (Rate.c 2))
  exact BitYBandBudget.total_rate k
    (((BitYCarried.kernelFee_rate (BitYCarried.entryFee_rate r)).add ((Rate.c 200).widen r.sign)).add (p.widen r.sign))

theorem paid_box (h : Roots q K) : Rectangles q (boxFee k N K) :=
  BitYClassBox.kernel_paid q.rh q.grh (BitYCarried.kernel (BitYCarried.guard h)) (loaded q)

theorem rectangles (p : Prices k Roots) : Prices k Rectangles := by
  obtain ⟨a,f,lt,r,each⟩ := p
  refine ⟨a,_,lt,box_rate k r,?_⟩
  filter_upwards [each] with n h
  exact fun q => paid_box q (h q)

def drawPrice (k N K : ℕ) :=
  BitYClassRetry.fee (boxFee k N K+BitYClassProposal.cost N (drawLimits N (raw k N)))
    (drawLimits N (raw k N)).outer

theorem draw_rate {X : ℕ→Type} {f : Cost X} (k : ℕ) (h : Rate 0 f) :
    Rate 0 (fun N x=>drawPrice k N (f N x)) := by
  have g := (box_rate k h).add (BitYClassProposal.cost_rate k)
  have u := BitYPrivate.raw_draw_outer_rate (X:=X) k
  exact (u.left ((g.add ((Rate.c 30).left u.size)).add (Rate.c 1100))).add (Rate.c 50)

theorem redraw (h : Roots q K) {x : T} {i : ℕ} (d : Within draw (loaded q) x i) :
    ∀ w : List Bool, ∃ z, Call x (.bits w) z (drawPrice k N K) ∧
      BitYClassRetry.Result (KalaiBinaryClassCursor.accepted q.rh q.grh N (drawLimits N (raw k N)) w) z := by
  obtain ⟨v,t,u⟩ := BitYClassRetry.prepare q.rh q.grh
    (BitYSparseCode.idx 9 (num N) (env:=loaded q) rfl)
    (BitYSparseCode.idx 0 (num (raw k N)) (env:=loaded q) rfl)
    (BitYClassProposal.attempts (paid_box q h))
  have same : x=v := BitYProbeCount.evaluation_unique d.value t.value
  rw [same]
  exact u
end
end BitYLast.Private
#print axioms BitYLast.Private.rectangles
#print axioms BitYLast.Private.redraw
