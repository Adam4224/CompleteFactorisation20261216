module

public import BitYLastBranches
public import BitYPublicReachedPhysical
public import BitYCertifiedPublic

@[expose] public section

/-! Price the installed public reader under a local trial bound and
a separate reconstruction bound only on successful row replies. -/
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

noncomputable def trial := YPrograms.code.BitAuxiliaryPaidTrial.trial
noncomputable def go := BitYPublic.Go.code trial

theorem installed :
    YPrograms.code.BitXUncut.readPublic = BitYFlagPublic.driver go ∧
    YPrograms.code.BitPublicFinalCursor.readSlotsWith = curry 4 validation ∧
    YPrograms.code.LiteralChronologicalBackend.verify = checkCode := ⟨rfl,rfl,rfl⟩

variable {k N : ℕ} (v : Visit k N)

def source :=
  letI := v.nz
  readPublic v.D v.out v.rh v.grh v.a v.known v.forms v.log v.bits

def terminalPrice (d u b g x r ρ : T) (l : ℕ) :=
  ∀ y, Eval (body go) (env go k N v.n v.m d u b g x v.bits ρ) y →
    Response N N.size (source v) y → Terminal r ρ (source v) y l

noncomputable def quote (o : ℕ) := chargeFor v (o+BitYPivot.top k N 0)

theorem publicRun {d u b g x r ρ : T} {o l : ℕ}
    (can : BitYFlagPhysical.CanRunReached v)
    (head : Header k N v.n v.m d u b g x ρ)
    (steps : BitYFlagTrial.ReachedRequired trial v g o)
    (last : terminalPrice v d u b g x r ρ l) :
    let _ := v.nz
    RData k N v.n v.m v.D d →
    Coefficients N v.n d.left → Coefficients N v.m d.right.left →
    AuxCalls v.D d (access N.size+500) →
    Lookups (PricedProbe v.D.P) (access N.size+15) v.out u →
    Lookups (fun _=>RNumbers) (BitYFlagPhysical.metadata N v.n v.m) v.a b →
    BitYPublic.Forms v.forms g (auxPrice N v.n v.m) →
    RRows (LatePrivateCutoffs.raw k N) v.log x →
    Output (applyTo (launch go) r) ρ (.bits v.bits) (quote v o+l+1650) := by
  intro inst hd hc he aux hp hb hg hx
  have t := BitYFlagTrial.trials_reached YPrograms.correct.BitAuxiliaryPaidTrial.trial v steps
  obtain ⟨y,c,q⟩ := can hd hc he aux hp hb hg t hx ρ
  have ck : Within (body go) (env go k N v.n v.m d u b g x v.bits ρ) y (quote v o) := c
  exact (consume (start head go) (launch_ok ck) (q:=source v) q (last y ck.value q)).mono (by omega)

end
end BitYLast
#print axioms BitYLast.installed
#print axioms BitYLast.publicRun
