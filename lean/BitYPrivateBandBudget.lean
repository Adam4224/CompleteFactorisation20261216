module

public import BitYRetainRange
public import BitYRetainBounds
public import BitYPrivateClassBudgetRate

@[expose] public section

/-! Numerical reservation for an entire class proposal after selecting a
legal rectangle. Large interval endpoints are charged through their widths. -/
namespace BitYBandBudget
open BitXCode BitYCost BitYBackend
open KalaiOuterAcceptance (scale)
open KalaiBinaryClassCursor (Limits)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open BitYPrivate (class_scale_rate raw_draw_block_rate raw_draw_chain_rate raw_draw_inner_rate)
open BitYArithmetic (powStepCost)
noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 3200000

def fcost (N : ℕ) (L : Limits) :=
  BitYRetain.price (2^(scale N+1)) L.blocks L.chain+30

def pcost (W : ℕ) := W.size*powStepCost (W+1)+18

def drawCost (N : ℕ) (L : Limits) :=
  let W := scale N+1
  let K := fcost N L+pcost W+pcost W+1000*W+1800
  50 + (K+30*L.inner.size+700+(L.inner*(K+30*L.inner.size+1100)+50))

def pickCost (N : ℕ) (L : Limits) :=
  let W := scale N+1
  BitYClassIndex.price (2^W) L.blocks + pcost W + 15*W+200

def join (p q : ℕ) := p+q+q+400

def budget (N : ℕ) (L : Limits) (R : ℕ) :=
  let d := drawCost N L
  let v := join d (join d (join d (join (pickCost N L) R)))
  v+v+90

variable {X : ℕ→Type} {k : ℕ}
theorem f_rate (k : ℕ) : Rate (X:=X) 0 (fun N _ => fcost N (drawLimits N (raw k N))) :=
  (BitYRetain.max_rate class_scale_rate (raw_draw_block_rate k) (raw_draw_chain_rate k)).add (Rate.c 30)

theorem p_rate : Rate (X:=X) 0 (fun N _ => pcost (scale N+1)) := by
  have c := Rate.c (X:=X)
  have w := (class_scale_rate (X:=X)).add (c 1)
  have n := w.add (c 1)
  have s := ((c 2).left (n.left (((c 64).left n).add (c 60)))).add (c 77)
  exact (w.size.left s).add (c 18)

theorem draw_rate (k : ℕ) : Rate (X:=X) 0 (fun N _ => drawCost N (drawLimits N (raw k N))) := by
  have c := Rate.c (X:=X)
  have w := (class_scale_rate (X:=X)).add (c 1)
  have K := ((((f_rate k).add p_rate).add p_rate).add ((c 1000).left w)).add (c 1800)
  have t := raw_draw_inner_rate (X:=X) k
  have d := K.add ((c 30).left t.size)
  exact (c 50).add ((d.add (c 700)).add ((t.left (d.add (c 1100))).add (c 50)))

theorem pick_rate (k : ℕ) : Rate (X:=X) 0 (fun N _ => pickCost N (drawLimits N (raw k N))) := by
  have c := Rate.c (X:=X)
  have w := (class_scale_rate (X:=X)).add (c 1)
  have h : Rate (X:=X) 0 (fun N _ => (2^(scale N+1):ℕ).size) := by
    simp only [Nat.size_pow]
    exact w.add (c 1)
  have r := BitYRetain.draws (A:=fun N _=>2^(scale N+1)) h (raw_draw_block_rate k)
  exact ((r.add p_rate).add ((c 15).left w)).add (c 200)

theorem total_rate {a : ℝ} {f : Cost X} (k : ℕ) (r : Rate a f) :
    Rate a (fun N x=>budget N (drawLimits N (raw k N)) (f N x)) := by
  have j {g h : Cost X} (u : Rate 0 g) (v : Rate a h) :
      Rate a (fun N x=>join (g N x) (h N x)) :=
    (((u.widen v.sign).add v).add v).add ((Rate.c 400).widen v.sign)
  have d := draw_rate (X:=X) k
  have t := j d (j d (j d (j (pick_rate k) r)))
  exact (t.add t).add ((Rate.c 90).widen r.sign)
end
end BitYBandBudget
#print axioms BitYBandBudget.total_rate
