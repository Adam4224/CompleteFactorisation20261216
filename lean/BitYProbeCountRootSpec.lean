module

public import BitYProbeCountDense
public import BitYProbeCountSort

@[expose] public section

namespace BitYProbeCount.Ticket.Prime
open BitXCode BitYCost BitYFeasible BitYPre
open BitProbeDensePaid (roots orderCharge)
open BitProbeDenseForest (field_value)
open NativeSampledPolynomial (ofForm)
open SignedCertificates (Probe)
open NativeProbePrimeAddress (value)
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

variable (v : Prime)
def outcome := roots v.val.F v.val.X v.val.d v.val.b v.val.tape.1 v.property
  v.val.guard v.val.tape.2.2

theorem field_length {rs : List (ZMod v.val.p)} (seen : v.field.1=some rs) :
    rs.length ≤ v.val.d := by
  let a := v.val.tape.1
  let _ : Fact (value a).Prime := v.hp
  let _ : Fact (@value v.val.X a).Prime := v.hp
  have h := (NativeProbeOperationalRoots.fieldRun_eq (ofForm v.val.F)
    v.val.X v.val.d v.val.b a v.property v.val.guard v.val.tape.2.2).symm.trans
      ((BitProbeDenseProposal.fieldRun_value v.val.F v.val.X v.val.d v.val.b a
        v.property v.val.tape.2.2).symm.trans
        ((field_value v.val.F v.val.X v.val.d v.val.b v.n a v.property v.val.tape.2.2).symm.trans seen))
  have good := NativeProbeLiteralProposal.fieldRun_sound (ofForm v.val.F)
    v.val.X v.val.d v.val.b a v.property v.val.guard v.val.tape.2.2 h
  let g := normalize (NativeProbeOrderedRoots.reduced (ofForm v.val.F) (@value v.val.X a))
  refine le_trans (le_of_eq (congrArg Multiset.card good)) ?_
  apply (Polynomial.card_roots' _).trans
  apply (NativeProbeSplitCore.start_degree g (Polynomial.monic_normalize (v.val.guard.good a))).trans
  unfold g NativeProbeOrderedRoots.reduced
  rw [Polynomial.natDegree_normalize]
  exact Polynomial.natDegree_map_le.trans v.val.guard.degree

theorem depleted (seen : v.field.1=none) : v.outcome = (none,v.field.2+1) := by
  unfold outcome roots
  dsimp only
  split
  · rfl
  · rename_i rs h
    exact (Option.some_ne_none _ (h.symm.trans seen)).elim

theorem complete {rs : List (ZMod v.val.p)} (seen : v.field.1=some rs) :
    ∃ probes : List (Probe (ofForm v.val.F)),
      v.outcome = (some probes,v.field.2+orderCharge rs.length v.val.b) ∧
      (∀ z ∈ probes, z.p=v.val.p) ∧
      probes.map (fun z => z.r.val) = (rs.map ZMod.val).insertionSort (· ≤ ·) := by
  unfold outcome roots
  dsimp only
  split
  · rename_i h
    exact (Option.some_ne_none _ (seen.symm.trans h)).elim
  · rename_i l h
    have eq : l=rs := Option.some.inj (h.symm.trans seen)
    subst rs
    refine ⟨_,rfl,?_,?_⟩
    · intro z hz
      have hmem := (List.mergeSort_perm _ _).mem_iff.mp hz
      obtain ⟨x,hx,rfl⟩ := List.mem_pmap.mp hmem
      rfl
    · rw [List.map_mergeSort (s:=fun a b : ℕ => decide (a ≤ b)) ?_,
        List.mergeSort_eq_insertionSort (· ≤ ·),List.map_pmap]
      · exact congrArg (List.insertionSort (· ≤ ·)) (List.pmap_eq_map (f:=ZMod.val) _)
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_pmap.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_pmap.mp hb
      exact decide_eq_decide.mpr (pair_fixed _ _ _)

end BitYProbeCount.Ticket.Prime
#print axioms BitYProbeCount.Ticket.Prime.complete
