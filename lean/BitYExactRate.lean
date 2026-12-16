module

public import BitYExactLoop
public import BitYLastReserve

@[expose] public section

/-! The exact coin contributes rate zero even when every block rejects.
The remaining table, selector and filter estimates share one schedule. -/
namespace BitYExact
open BitYBackend (Rate Cost)
open BitYCarried (Exact room)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open KalaiBinaryClassCursor (Limits)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

def cost (N : ℕ) (L : Limits) := fee (3+2*room N) L.blocks

theorem exact_run (N : ℕ) (L : Limits) : Exact N L (cost N L) := by
  intro s t hs ht bits ρ
  exact counted (hs.trans (by omega)) ht _ _ _

theorem cost_rate {X : ℕ→Type} (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => cost N (drawLimits N (raw k N))) := by
  have c := Rate.c (X:=X)
  have w := (c 3).add ((c 2).left (BitYCarried.span_rate BitYPrivate.class_scale_rate))
  have b := BitYPrivate.raw_draw_block_rate (X:=X) k
  have h := (w.left (((c 15).left w.size).add (c 50))).add (c 11)
  have v := (h.add (BitYClassLabel.root_rate w)).add ((c 300).left w)
  have u := ((v.add ((c 100).left b)).add ((c 20).left (b.left w))).add (c 3000)
  exact ((b.left u).add ((c 15).left b)).add (c 550)
end
end BitYExact

namespace BitYLast.Private
open BitYBackend (Rate Cost)
open BitYResume (Request)
open BitYCarried (Prep Pick Finish Property)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open Filter
noncomputable section
variable {k N : ℕ}

def LocalRoots (_q : Request k N) (A C D : ℕ) :=
  let L := drawLimits N (raw k N)
  ∃ P : Property N, Prep N L P A ∧ Pick N L P C ∧ Finish N D

def LocalCosts (k : ℕ) :=
  ∃ f h p : Cost (Request k), Rate 0 f ∧ Rate 0 h ∧ Rate 0 p ∧
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, LocalRoots q (f N q) (h N q) (p N q)

theorem include_coin (h : LocalCosts k) : ArithmeticCosts k := by
  obtain ⟨f,g,p,x,y,z,t⟩ := h
  refine ⟨f,_,g,p,x,BitYExact.cost_rate k,y,z,?_⟩
  filter_upwards [t] with n each
  intro q
  obtain ⟨P,a,b,c⟩ := each q
  exact ⟨P,a,BitYExact.exact_run _ _,b,c⟩
end
end BitYLast.Private
#print axioms BitYExact.exact_run
#print axioms BitYLast.Private.include_coin
