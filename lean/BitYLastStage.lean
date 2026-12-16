module

public import BitYLastTicket
public import BitYLastUniform

@[expose] public section

/-! One local auxiliary operation allowance and one allowance on
actual final-row continuations suffice. Prices are indexed by the
histories which reach this point, before taking a uniform envelope. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYFlagPublic (Visit body env)
open BitYFlagPhysical (auxPrice chargeFor)
open BitYProbeCount (access RNumbers)
open BitYFlag (RData AuxCalls PricedProbe Response)
open BitYBaseCalls (Coefficients)
open BitYFamily (Lookups)
open BitYBackend (Rate Cost)
open BitYPublic (RRows)
open BitXUncut (readPublic)
open Filter
open BitYDispatch (ceiling)
open LateAuxiliarySchedule (charge)

structure Stage (k N : ℕ) where
  v : Visit k N
  d : T
  u : T
  b : T
  g : T
  x : T
  r : T
  ρ : T
  head : Header k N v.n v.m d u b g x ρ
  hd : let _ := v.nz; RData k N v.n v.m v.D d
  hc : Coefficients N v.n d.left
  he : Coefficients N v.m d.right.left
  aux : let _ := v.nz; AuxCalls v.D d (access N.size+500)
  hp : let _ := v.nz; Lookups (PricedProbe v.D.P) (access N.size+15) v.out u
  hb : Lookups (fun _=>RNumbers) (BitYFlagPhysical.metadata N v.n v.m) v.a b
  hg : let _ := v.nz; BitYPublic.Forms v.forms g (auxPrice N v.n v.m)
  hx : RRows (LatePrivateCutoffs.raw k N) v.log x

namespace Stage
variable {k N : ℕ} {X Y : ℕ→Type} (s : Stage k N)

def Reads (B : ℕ) := Output (applyTo (launch go) s.r) s.ρ (.bits s.v.bits) B
def Trial (o : ℕ) := BitYFlagTrial.ReachedRequired trial s.v s.g o
def End (l : ℕ) := terminalPrice s.v s.d s.u s.b s.g s.x s.r s.ρ l

theorem run {o l : ℕ} (free : BitYFlagPhysical.CanRunReached s.v)
    (h : s.Trial o) (t : s.End l) : s.Reads (quote s.v o+l+1650) :=
  publicRun s.v free s.head h t s.hd s.hc s.he s.aux s.hp s.hb s.hg s.hx

variable (atStage : ∀ N,X N→Stage k N)

def Trials :=
  ∃ o : Cost X, Rate 0 o ∧ ∀ᶠ N : ℕ in atTop,∀ x : X N,(atStage N x).Trial (o N x)

def Ends :=
  ∃ (a : ℝ) (l : Cost X), a<ceiling k ∧ Rate a l ∧
    ∀ᶠ N : ℕ in atTop,∀ x : X N,(atStage N x).End (l N x)

theorem uniform (late : 15≤k) (h : Trials atStage) (e : Ends atStage) :
    ∃ (a : ℝ) (l : ℕ→ℕ), a<ceiling k ∧ Rate (X:=Y) a (fun N _=>l N) ∧
      ∀ᶠ N : ℕ in atTop,∀ x : X N,(atStage N x).Reads (l N) := by
  obtain ⟨o,fast,runTrial⟩ := h
  obtain ⟨a,l,gap,lim,finish⟩ := e
  have p := BitYFlagTrial.rate late (fun N (x : X N)=>(atStage N x).v) fast
  let c := LateAuxiliarySchedule.base k + charge k
  have both := (p.widen (le_max_left c a)).add (lim.widen (le_max_right c a))
  obtain ⟨b,g,hi,small,up⟩ :=
    envelope (Y:=Y) (max_lt (slack late) gap) (both.add ((Rate.c 1650).widen both.sign))
  refine ⟨b,g,hi,small,?_⟩
  filter_upwards [runTrial,finish,up,BitYFlagPhysical.execute_reached late] with N r f u h
  intro x
  exact ((atStage N x).run (h _) (r x) (f x)).mono (u x)

end Stage
end
end BitYLast
#print axioms BitYLast.Stage.uniform
