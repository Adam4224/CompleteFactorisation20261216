module

public import BitYHandleQueue
public import BitYLastRowSource

@[expose] public section

/-! Recover the uniform access price on the actual backend frame.
The mark, queue, and archive run with the installed trial function. -/
namespace BitYLast.Backend
open BitXCode BitYCost BitYPublic
open BitYFlagPublic (body env)
open BitYFlagPhysical (price)
open BitYFlag (Ready Retained Response RPivots)
open BitYSetup (get)
open BitYBackend (Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)
open Filter
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 32000
variable {k N : ℕ}

def Retains (s : Stage k N) :=
  ∀ y, Eval (body go) (env go k N s.v.n s.v.m s.d s.u s.b s.g s.x s.v.bits s.ρ) y →
    Retained (price k N s.v.n s.v.m) N N.size (source s.v) y

theorem retains (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Stage k N, Retains s := by
  filter_upwards [BitYFlagPhysical.enough late] with N enough
  intro s y ev
  let _ := s.v.nz
  obtain ⟨fit,le,time⟩ := enough _ _ s.v.dn s.v.dm s.v.D
  have w := BitYFlag.ready_bundle s.hd s.hc s.he s.aux s.v.known s.hp s.hb fit le time
  have hg : Fields.RForms (BitPublicPivotCursor.draws s.v.D).length s.v.m s.v.forms s.g := by
    rintro i _ rfl
    obtain ⟨a,j,h,r,_⟩ := s.hg i
    exact ⟨a,h.value,r⟩
  obtain ⟨z,run,hz⟩ := BitYFlagPublic.resident (rh:=s.v.rh) (grh:=s.v.grh)
    YPrograms.correct.BitAuxiliaryPaidTrial.trial s.hd s.hb.value w hg s.hx s.v.bits s.ρ
  rw [BitYProbeCount.evaluation_unique ev run]
  exact hz

theorem handles {s : Stage k N} {y : T} (z : Final k N)
    (keep : Retains s)
    (ev : Eval (body go) (env go k N s.v.n s.v.m s.d s.u s.b s.g s.x s.v.bits s.ρ) y)
    (rep : Response N N.size (source s.v) y)
    (hit : ∃ t, source s.v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t))
    (log : let _ := s.v.nz; z.call.archive.privateRows=numericalRows k N s.v.log) :
    let e := lastEnv s.r y.left.left s.ρ
    Ready z.call.F (get e 2) (price k N s.v.n s.v.m) ∧
    RRows (raw k N) z.call.archive.privateRows (get e 4) ∧
    RPivots N.size z.call.archive.pivotRows (get e 1) := by
  let _ := s.v.nz
  obtain ⟨t,eq⟩ := hit
  have paid := keep y ev
  rw [eq] at paid rep
  obtain ⟨_,rfl,v,w,rfl,h,_⟩ := rep
  obtain ⟨f,_,out,hf,p,x,rfl,hp,hx⟩ := h.2.1
  obtain ⟨u,eq1,i,j,eq2,ready,_⟩ := paid
  cases eq1
  cases eq2
  let e := lastEnv s.r v s.ρ
  change Ready z.call.F v.right.left.left _ ∧ RRows _ _ (get e 4) ∧ RPivots _ _ v.right.left.right.left
  refine ⟨ready,?_,?_⟩
  · have a : get e 4 = s.x := s.head.log
    rw [a,log]
    exact BitYFlagSolve.log_repr s.hx
  · rw [out]
    exact hp

end
end BitYLast.Backend
#print axioms BitYLast.Backend.handles
#print axioms BitYLast.Backend.retains
