module

public import BitYFlagProbeAccess
public import BitYSetupCalls

@[expose] public section

/-! Field invocations use priced inner vectors. The same family driver
then keeps both levels of lookup bounds. -/
namespace BitYFlag
open BitXCode BitYCost BitYProbeCount BitProbePaidLoops
open NativeInitializedField (Proposal)
open NativeProbeIdealField (Population)
open RoughReachedSetupData (ProbeNumbers)
open BitIntegerProbeCursor (Exact)
open BitProbePaidCursor (report field packet proposalCap report_bound)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
noncomputable section

open BitYFamily BitProbePaidCursor RoughReachedSetupData
variable {N m : ℕ} {n : FieldSlot m → ℕ}
  (P : ∀ i, Proposal N (n i)) (F : ∀ i, FieldIncidences.Form (n i+2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (width N)) (ok : Correct) (A : ℕ)

variable {d p f y : T} {L K B H : ℕ}

theorem pricedDraw (h : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, fieldPrice N (n i) A (F i) (a i) 220 K ≤ B) (ρ : T) (bits : List Bool) :
    Draws (PricedProbe P) (draw P F same a cert ok A)
      (.pair (.lam (fieldTerm reportProgram)) (env reportProgram ρ N m d p f y A bits))
      1 (drawsPrice N L B) := by
  intro i
  obtain ⟨u,v,z,hd,hp,hf,hy,hz,hr⟩ := h i
  refine ⟨_,Call.body Within.lam,?_⟩
  intro xs
  let t := inside reportProgram ρ N m d p f y A bits i xs
  have ix := exact_cost (BitYTrie.frame_counted 1 (slot i) (ρ:=t) rfl)
  have hN := exact_cost (BitYTrie.frame_counted 12 (num N) (ρ:=t) rfl)
  have hA := exact_cost (BitYTrie.frame_counted 3 (num A) (ρ:=t) rfl)
  have x := hd.run (exact_cost (BitYTrie.frame_counted 10 d (ρ:=t) rfl)) ix
  have b := hp.run (exact_cost (BitYTrie.frame_counted 9 p (ρ:=t) rfl)) ix
  have c := hf.run (exact_cost (BitYTrie.frame_counted 8 f (ρ:=t) rfl)) ix
  have j := hy.run (exact_cost (BitYTrie.frame_counted 6 y (ρ:=t) rfl)) ix
  have stream : Within .arg t (.bits xs) 2 := .arg
  obtain ⟨r,e,he⟩ := probe_invoke hN x b (BitYSeed.unary_count widthFast hN)
    .literal hA c .literal j .literal stream hz (hr t)
  have le := fees i
  exact ⟨r,Call.body (e.mono (by unfold drawsPrice; omega)),he⟩

theorem pricedFamily (h : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, fieldPrice N (n i) A (F i) (a i) 220 K ≤ B)
    (source : ∀ i, fieldCap A N (F i) (a i) ≤ H) (ρ : T) (bits : List Bool) :
    ∃ v, Within (driver reportProgram) (env reportProgram ρ N m d p f y A bits)
      v (fullPrice N m L B H) ∧
      RRun (Lookups (PricedProbe P) (access m+15)) (family P F same a cert ok A bits) v := by
  let t := env reportProgram ρ N m d p f y A bits
  have draws := pricedDraw P F same a cert ok A h fees ρ bits
  have val : ∀ i xs, (draw P F same a cert ok A i xs).2 ≤ H := by
    intro i xs
    exact (field_bound _ _ _ _ _ _ _ _ _).trans (source i)
  obtain ⟨v,played,hv⟩ := body t draws val bits
  have count := exact_cost (BitYTrie.frame_counted 9 (num m) (ρ:=t) rfl)
  refine ⟨v,?_,hv⟩
  exact (Within.app (Within.app (Within.app .lam count .lam) .lam .lam)
    Within.arg played).mono (by unfold fullPrice; omega)


end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.pricedFamily
