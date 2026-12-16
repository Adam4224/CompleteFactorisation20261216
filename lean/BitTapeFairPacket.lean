module

public import BitTapeFairCylinder
public import BitTapePacketStream

@[expose] public section

/-! Exact finite packet events and independence from the remaining
stream. An event imposed on the suffix may depend on the packet. -/
noncomputable section
namespace BitTape.Fair
open MeasureTheory
open BitZFair (law)
open LiteralSparsePacket (write write_length)
open SparseFiniteSolver (events mem_events)
open Packet (sample Data covers_write)
set_option synthInstance.maxSize 16000
set_option maxHeartbeats 2400000

variable {j m n k : ℕ}

def eventTail (p : ℕ) (E : Data j m n k → Prop) (S : Data j m n k → Set Stream) : Set Stream :=
  {w | E (sample j m n k w p) ∧ drop (p+(j+(3*m+n)*k)) w ∈ S (sample j m n k w p)}

theorem tail_eq (p : ℕ) (E : Data j m n k → Prop) (S : Data j m n k → Set Stream) :
    eventTail p E S = ⋃ t ∈ events E, withTail p (write t) (S t) := by
  ext w
  simp only [eventTail,withTail,cylinder,Set.mem_ofPred_eq,Set.mem_iUnion,mem_events,
    Set.mem_inter_iff,Set.mem_preimage,covers_write,write_length]
  constructor
  · exact fun ⟨h,g⟩ => ⟨_,h,rfl,g⟩
  · rintro ⟨t,h,e,g⟩
    rw [e]
    exact ⟨h,g⟩

theorem measurable_eventTail (p : ℕ) (E : Data j m n k → Prop)
    {S : Data j m n k → Set Stream} (hs : ∀ t, MeasurableSet (S t)) :
    MeasurableSet (eventTail p E S) := by
  rw [tail_eq]
  exact MeasurableSet.biUnion (events E).countable_toSet (fun t _ => measurable_withTail _ _ (hs t))

theorem sum_tail (p : ℕ) (E : Data j m n k → Prop) {S : Data j m n k → Set Stream}
    (hs : ∀ t, MeasurableSet (S t)) :
    law.real (eventTail p E S) = (1/2)^(j+(3*m+n)*k) * ∑ t ∈ events E, law.real (S t) := by
  have hd : (↑(events E) : Set _).PairwiseDisjoint (fun t => withTail p (write t) (S t)) := by
    intro a _ b _ ne
    apply Set.disjoint_left.mpr
    intro w ha hb
    exact ne (((covers_write w p a).mp ha.1).symm.trans ((covers_write w p b).mp hb.1))
  rw [tail_eq,measureReal_biUnion_finset hd (fun t _ => measurable_withTail _ _ (hs t))]
  simp only [withTail_mass _ _ (hs _),write_length,Finset.mul_sum]

def event (p : ℕ) (E : Data j m n k → Prop) : Set Stream :=
  {w | E (sample j m n k w p)}

theorem measurable_event (p : ℕ) (E : Data j m n k → Prop) : MeasurableSet (event p E) := by
  simpa only [eventTail,event,Set.mem_univ,and_true] using
    measurable_eventTail p E (S:=fun _ => Set.univ) (fun _ => MeasurableSet.univ)

theorem probability (p : ℕ) (E : Data j m n k → Prop) :
    law.real (event p E) = (events E).card / (2:ℝ)^(j+(3*m+n)*k) := by
  have h := sum_tail p E (S:=fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  simp only [eventTail,Set.mem_univ,and_true,probReal_univ,Finset.sum_const,
    nsmul_eq_mul,mul_one,one_div,inv_pow] at h
  rw [event,h,div_eq_mul_inv,mul_comm]

theorem independent (p : ℕ) (E : Data j m n k → Prop) {S : Set Stream} (hs : MeasurableSet S) :
    law.real (event p E ∩ drop (p+(j+(3*m+n)*k)) ⁻¹' S) =
      law.real (event p E) * law.real S := by
  change law.real (eventTail p E (fun _ => S)) = _
  rw [sum_tail p E (S:=fun _ => S) (fun _ => hs),probability,Finset.sum_const,nsmul_eq_mul,
    one_div,inv_pow,div_eq_mul_inv]
  ring

end BitTape.Fair
#print axioms BitTape.Fair.sum_tail
#print axioms BitTape.Fair.probability
#print axioms BitTape.Fair.independent
