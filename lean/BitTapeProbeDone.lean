module

public import BitTapeProbeRest

@[expose] public section

/-! The probe prefix is now generated on the physical tapes. Only a
successful table needs a continuation. -/
noncomputable section
namespace BitTape.Probe.Rest
open BitTape.Compact (Stack bin)
open BitTape.PreHit.Main
open BitTape.PreHit.Main.Front (Wide Mem bank)
open BitTape.PreHit
open BitPublicAttempt (Ready)
open BitXHeap (Safe)
open BitYBackend (Final Rate Cost)
open ReachedVerifiedFactorOutput (Factor)
open FifthIncomingNormalization (M)
open BitYDispatch (ceiling)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 4800000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
variable {k N n K q : ℕ} {u w t v : List Bool}
open BitTape.Opening.Post (mount parsed)

variable (B : Draw.Block Wide) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (P : Block Bundle.Slot)

def Funded (k : ℕ) : Prop :=
  ∃ (data : Bundle.Data k) (a : ℝ) (s : ℕ → ℕ) (cost : Cost (Final k)), a<ceiling k ∧ 2*base k≤a ∧
    Rate (X:=fun _ => Unit) a (fun N _ => s N) ∧ Rate (2*base k) cost ∧
    Capture B rh grh k s data ∧ Bundle.Fields P k cost data

theorem reduce (late : 15≤k) (paid : Funded B rh grh P k) :
    Opening.Carry.Funded (produce B) rh grh P k := by
  obtain ⟨data,a,s,cost,gap,le,h,g,capture,fields⟩ := paid
  obtain ⟨K,q,ok⟩ := valid late
  have rate := (fits (X:=fun _ => Unit) late K q).widen le
  exact ⟨data,a,(fun N => price k K q N (s N)),cost,gap,le,(rate.add ((Rate.c 1).widen h.sign)).add h,g,
    rows B rh grh (s:=s) ok capture,fields⟩

theorem certified (region : BitProbeZeroFree.ZeroFree)
    (often : ∃ᶠ k : ℕ in atTop, Funded B rh grh P k) :
    DFS.Certified (Node.block (Mix.engine (Bundle.producer (Opening.Post.program (produce B)) P)
      Pre.block)) ((64/9:ℝ)^(1/3:ℝ)) := by
  apply Opening.Carry.certified _ _ _ _ region
  exact (often.and_eventually (eventually_ge_atTop 15)).mono (fun _ h => reduce B rh grh P h.2 h.1)

end BitTape.Probe.Rest
#print axioms BitTape.Probe.Rest.certified
