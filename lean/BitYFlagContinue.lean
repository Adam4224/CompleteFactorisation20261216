module

public import BitYFlagSolve
public import BitXUncutPublic

@[expose] public section

/-! Transport log and pivot indices without copying the rows. -/
namespace BitYFlagSolve
open BitXCode BitYCost BitYFlag
open BitYPublic (RRows)
open BitYSparseCode (push idx)
open NativeMixedLedger (Family FieldSlot)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open MainInternalChildLoop (Outcome)
open BitXUncut (solve)
open BitYProbeCount (lambdas)
open BitXCode (index)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
noncomputable section
variable {N m k s B K j : ℕ} {F : Family N k} {rs : Returned m}
  {f x y t : T} {packer : PivotRows s → PivotRows k}

open LateOpenedProbePayoff (Data)
open BitPublicPivotCursor (draws)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicSparseReserve (pack markWidthWith)
open LateUniformProbeFamily (width)
open BitPublicResidentField (family)
open BitPublicPaidTerminal (numericalRows rawAgreement)
variable {n : ℕ} [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}
  {log : Returned (LatePrivateCutoffs.raw k N)}

theorem pivot_repr (D : Data k N n m) (ps : PivotRows (draws D).length) (y : T)
    (h : RPivots (draws D).length ps y) : RPivots N.size (pack D ps) y := by
  induction ps generalizing y with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := h
    obtain ⟨a,b,rfl,ha,c,d,rfl,hc,hd⟩ := hu
    exact ⟨_,_,rfl,⟨_,_,rfl,ha,_,_,rfl,hc,hd⟩,ih _ hv⟩

theorem log_repr (h : RRows (LatePrivateCutoffs.raw k N) log x) :
    RRows (BitPrivateInitializedSlot.raw k N) (numericalRows k N log) x := by
  have transport {u v : ℕ} (e : u=v) (r : Returned u) (h : RRows u r x) :
      RRows v (cast (congrArg Returned e) r) x := by subst v; exact h
  exact transport (rawAgreement k N) log h

def «continue» (D : Data k N n m) (out : D.Probes) (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=numbers (D.P i) (width N))
    (log : Returned (LatePrivateCutoffs.raw k N))
    (p : ReachedAuxiliaryPivot.Returned N (draws D).length) :=
  solve (family D out a known) (numericalRows k N log) (pack D) (markWidthWith k N n m a) p

abbrev Respond (N s : ℕ) := Arrow (ROutcome N (RPivots s)) fun _=>Arrow (RL RB) fun _=>
  Response N N.size

theorem continue_exact (hf : RFamily N N.size (family D out a known) f)
    (hr : RRows (LatePrivateCutoffs.raw k N) log x) :
    Respond N (draws D).length («continue» D out a known log) (reader f x (markWidthWith k N n m a)) := by
  intro p t h
  refine ⟨_,(Call.body Within.lam).value,?_⟩
  intro bits z hz
  rw [BitYCoin.input_repr bits z hz]
  obtain ⟨_,r⟩ := ready hf
  obtain ⟨v,e,hv⟩ := response hf r (log_repr hr) (pivot_repr D) h (markWidthWith k N n m a) bits
  exact ⟨v,e.value,hv⟩

noncomputable def closure (f x j : T) :=
  T.mk (.literal (.lam body)) (.mk f (.mk x j))

omit [NeZero N] in
theorem closure_count {A B C ρ : T} {i l w : ℕ}
    (ha : Within A ρ f i) (hb : Within B ρ x l) (hc : Within C ρ (num j) w) :
    Within (closure A B C) ρ (reader f x j) (i+l+w+4) :=
  (Within.literal.mk (ha.mk (hb.mk hc))).mono (by omega)

end
end BitYFlagSolve
set_option linter.hashCommand false in
#print axioms BitYFlagSolve.continue_exact
