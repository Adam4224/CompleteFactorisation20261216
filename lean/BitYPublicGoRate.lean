module

public import BitYPublicGoCount
public import BitYPublicPlanRate
public import BitYPublicMountedRate
public import BitYPublicBundle

@[expose] public section

/-! Rate of the entire scheduled front of the public reader, before
the actual solver. The preceding table and trial receipts may be
different for every captured request. -/
noncomputable section
namespace BitYPublic
open Filter BitYBackend BitYPivot
open BitAuxiliaryNumberSchedule (mount)
open LateAuxiliarySchedule (base charge)
open BitYSparse (auxBits)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {k : ℕ} (late : 15 ≤ k)

theorem bundle_rate {X : ℕ → Type} (L : Cost X) :
    Rate 0 (fun N (x : X N) => fee N (L N x)) := by
  have s := Rate.bits (X:=X)
  have c := Rate.c (X:=X)
  have a := s.left (((c 15).left s.size).add (c 30))
  have b := (s.left ((((c 30).left s.size).add (a.add (c 500))).add (c 70))).add (c 5)
  exact (b.add ((c 38).left s)).add (c 40)

namespace Go

def width (k N : ℕ) := N.size+auxBits k N
theorem depth (k N : ℕ) : (mount k N).tail.length ≤ (k+1)^2 :=
  (Nat.le_succ _).trans (BitAuxiliaryQuotation.depth k N)

include late
theorem width_ok : ∀ᶠ N : ℕ in atTop, Mounted.Width (mount k N) (width k N) := by
  filter_upwards [parameters late] with N h
  exact ⟨(Nat.size_le_size h.2.1).trans (Nat.le_add_right _ _),
    fun R hr => (h.2.2 ⟨R,hr⟩).2.2.trans (Nat.le_add_left _ _),
    fun R hr => (Nat.size_le_size (h.2.2 ⟨R,hr⟩).2.1).trans (Nat.le_add_right _ _)⟩

theorem price_rate {own K L : Cost (Request k)} (o : Rate 0 own) (f : Rate 0 K) (b : Rate 0 L) :
    Rate (base k+charge k) (fun N (x : Request k N) =>
      price k N x.m x.fields (width k N) (own N x) ((k+1)^2) (K N x) (L N x) x.log) := by
  have c := Rate.c (X:=Request k)
  have s := Rate.bits (X:=Request k)
  have w := s.add (Rate.small (aux_small k))
  have v := Mounted.source_rate late (c 0) o w ((k+1)^2)
  have pivot := Pivot.total_rate late (c 0) (((f.add b).widen v.sign).add v) v
  have count : Rate 0 (fun _ (x : Request k _) => x.fields) :=
    s.mono (Eventually.of_forall fun _ x => x.fields_eq.le)
  have len := (count.left (((c 15).left count.size).add (c 16))).add (c 5)
  have sign := pivot.sign
  have a : 2*base k ≤ base k+charge k := by
    have e : 0 ≤ LateAuxiliarySchedule.epsilon k := by unfold LateAuxiliarySchedule.epsilon; positivity
    unfold charge
    linarith
  have t := (((c 2).left (Plan.mount_rate k)).widen sign).add ((demands_rate late).widen a)
  exact ((t.add (len.widen sign)).add pivot).add ((c 300).widen sign)

end Go
end BitYPublic
#print axioms BitYPublic.Go.price_rate
