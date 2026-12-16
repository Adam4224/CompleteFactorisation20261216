module

public import BitYFlagLimit

@[expose] public section

/-! The public reader with actual setup and access prices. Only the local
transaction visits remain a parameter of the public phase. -/
namespace BitYFlagPhysical
open BitXCode BitYCost
open BitYFeasible (Small)
open BitYProbeCount (access RNumbers)
open BitYFamily (Lookups)
open BitYFlag (headCost Fits)
open BitYSetup.Field (formBits)
open BitYSetup.Field.Guard (read)
open BitYSeed (natural mainScaleCost auxScaleCost mainSize auxSize)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainHeight_eq auxiliaryHeight_eq)
open BitNumericalSetupCursor (mainScale auxScale mainScale_eq auxScale_eq)
open BitYBackend (Rate Cost)
open BitYFlagPublic (Visit)
open Filter
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers numbers_exact)
open LateUniformProbeFamily (width)
open LateOpenedFamilyBudget (levels)
open FifthIncoming (fieldPrimes offsets)
open FiniteGaussianCost (radius)
open FifthWindowCase (mainDegree)
open LateAuxiliarySchedule (fieldDegree)
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
noncomputable section
variable {k N n m : ℕ} {X : ℕ→Type}

open BitYFlag (RData PricedProbe AuxCalls)
open BitYFlagPublic (env body)
open BitYPublic
open BitPublicPivotCursor (draws auxSlot)
open BitYBaseCalls (Coefficients)
open LateAuxiliarySchedule (base charge)
open BitXUncut (readPublic)

def chargeFor (v : Visit k N) (own : ℕ) :=
  v.bill (metadata N v.n v.m) (validPrice N v.n v.m) (Go.width k N)
    own ((k+1)^2) (auxPrice N v.n v.m) (price k N v.n v.m)

theorem rate (late : 15≤k) (v : ∀ N,X N→Visit k N)
    {o : Cost X} (h : Rate 0 o) :
    Rate (base k+charge k) (fun N x=>chargeFor (v N x) (o N x)) :=
  BitYFlagPublic.total_rate late v (metadata_rate late v) (validPrice_rate late v) h
    (auxPrice_rate late v) (price_rate late v)

def CanRun (v : Visit k N) :=
  letI := v.nz
  ∀ {run d u b g x : T} {own : ℕ},
    RData k N v.n v.m v.D d →
    Coefficients N v.n d.left → Coefficients N v.m d.right.left →
    AuxCalls v.D d (access N.size+500) →
    Lookups (PricedProbe v.D.P) (access N.size+15) v.out u →
    Lookups (fun _=>RNumbers) (metadata N v.n v.m) v.a b →
    BitYPublic.Forms v.forms g (auxPrice N v.n v.m) →
    Go.Trials run k N v.m v.rh v.grh (draws v.D) v.forms g
      (fun i=>(v.a (auxSlot v.D i)).bad) (auxPrice N v.n v.m) own →
    BitYPublic.RRows (LatePrivateCutoffs.raw k N) v.log x →
    ∀ ρ,∃ y, Within (body (Go.code run)) (env (Go.code run) k N v.n v.m d u b g x v.bits ρ) y
      (chargeFor v own) ∧
      BitYFlag.Response N N.size (readPublic v.D v.out v.rh v.grh v.a v.known v.forms v.log v.bits) y

theorem execute (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ v : Visit k N,CanRun v := by
  filter_upwards [enough late,valid late,Go.width_ok late] with N lim vals w
  intro v
  let _ := v.nz
  intro run d u b g x own hd hc he aux hp hb hg trials hx ρ
  obtain ⟨fit,le,time⟩ := lim _ _ v.dn v.dm v.D
  have r := BitYFlag.ready_bundle hd hc he aux v.known hp hb fit le time
  have probes : Arrow (BitYFamily.I N.size) (BitYFamily.Q v.D.P) v.out u := by
    intro i z hz
    obtain ⟨y,a,h⟩ := hp.value i z hz
    exact ⟨y,a,h.value⟩
  have fam := BitYFlag.bundle_exact v.known hd probes hb.value
  exact BitYFlagPublic.counted hd aux hb (vals _ _ v.dn v.dm v.D v.a v.known hb)
    fam r hx hg trials w (Go.depth k N) v.bits ρ

end
end BitYFlagPhysical
set_option linter.hashCommand false in
#print axioms BitYFlagPhysical.execute
