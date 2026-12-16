module

public import BitYPublicSelectPrice
public import BitYFlagGateNeeded
public import BitYFlagGateSlope

@[expose] public section

/-! Width-only child preprocessing budget on a decoded point and a
report returned by the installed auxiliary factor extractor. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitYFlagGates (slopeCost slope_bound slope_rate needCode needPrice needPrice_rate needed_run)
open BitYBackend (Rate Cost)
open BitYSparse (GoodReport FactorRoom)
open Transaction (Request RReport)
open FifthPrintedGateWiring (Report)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

def install : Prop :=
  YPrograms.code.BitPrivateChildrenInput.childList = Select.code needCode

def prep (N M : ℕ) := slopeCost N M + Select.price (3*N.size+1) (needPrice N)

theorem prep_rate {X : ℕ→Type} {m : Cost X} (h : Rate 0 m) :
    Rate 0 (fun N x=>prep N (m N x)) :=
  (slope_rate h).add (Select.price_rate (((Rate.c 3).left Rate.bits).add (Rate.c 1))
    (needPrice_rate X))

theorem ready {p : Request} {v : ℕ×ℕ} {s : Report} {y : T} {M : ℕ}
    (eq : install) (width : v.1.size+v.2.size≤M)
    (hb : p.bad.natAbs.size≤p.N.size^3+1) (good : GoodReport (3*p.N.size+1) s)
    (hs : RReport s y) : Ready p v s y (prep p.N M) := by
  have ask : Select.Asks needCode p.bad s.factors y.left (needPrice p.N) := by
    intro q n h a b c ρ i j k ha hb' hc
    have small : q.size ≤ 3*p.N.size+1 := (FactorRoom.label good h).1
    exact needed_run good hb small hs.1 ha hb' hc
  constructor
  · intro q h
    exact (slope_bound width h).trans (Nat.le_add_right _ _)
  · intro a b c ρ i j k ha hb' hc
    unfold install at eq
    rw [eq]
    obtain ⟨z,t,r⟩ := Select.counted good ask hs.1 ha hb' hc
    exact ⟨z,t.mono (by unfold prep; omega),r⟩

end BitYPublic.Children
#print axioms BitYPublic.Children.ready
