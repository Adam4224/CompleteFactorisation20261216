module

public import ProbePrintedSupply

@[expose] public section

/-! Astra 6.2. Root enumeration required by the ideal sampler is
an ordinary finite polynomial root list, with no prime-ideal oracle. -/

noncomputable section
namespace ProbeRootEnumeration
open Polynomial SignedCertificates Finset
open scoped Classical

def atPrime (f : ℤ[X]) (p : ℕ) (hp : p.Prime) : Finset (Probe f) := by
  letI : Fact p.Prime := ⟨hp⟩
  let R := (f.aroots (ZMod p)).toFinset
  let tag (r : R) : Probe f := ⟨p, hp, r.val,
    (mem_aroots'.mp (Multiset.mem_toFinset.mp r.property)).2⟩
  have inj : Function.Injective tag := by
    intro a b e
    apply Subtype.ext
    exact ZMod.val_injective p (congrArg (fun q : Probe f => q.r.val) e)
  exact R.attach.map ⟨tag, inj⟩

def roots (f : ℤ[X]) (p : ℕ) : List (Probe f) :=
  if hp : p.Prime then (atPrime f p hp).toList else []

theorem no_duplicates (f : ℤ[X]) (p : ℕ) : (roots f p).Nodup := by
  rw [roots]
  split
  · exact Finset.nodup_toList _
  · simp

theorem prime_label (f : ℤ[X]) (p : ℕ) (q : Probe f) (mem : q ∈ roots f p) : q.p = p := by
  rw [roots] at mem
  split at mem
  · rw [Finset.mem_toList, atPrime] at mem
    obtain ⟨r,_, rfl⟩ := Finset.mem_map.mp mem
    rfl
  · simp at mem

theorem complete (f : ℤ[X]) (q : Probe f) (hn : f.map (algebraMap ℤ (ZMod q.p)) ≠ 0) :
    q ∈ roots f q.p := by
  cases q with
  | mk p hp r hr =>
    letI : Fact p.Prime := ⟨hp⟩
    rw [roots, dif_pos hp, Finset.mem_toList, atPrime]
    have mr : r ∈ (f.aroots (ZMod p)).toFinset :=
      Multiset.mem_toFinset.mpr (mem_aroots'.mpr ⟨hn, hr⟩)
    exact Finset.mem_map.mpr ⟨⟨r,mr⟩, Finset.mem_attach _ _, rfl⟩

theorem length_le_degree (f : ℤ[X]) (p : ℕ) : (roots f p).length ≤ f.natDegree := by
  rw [roots]
  split
  · rename_i hp
    letI : Fact p.Prime := ⟨hp⟩
    rw [Finset.length_toList, atPrime, Finset.card_map, Finset.card_attach]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans natDegree_map_le)
  · exact Nat.zero_le _

theorem complete_of_leading_unit (f : ℤ[X]) (q : Probe f) (h : (f.leadingCoeff : ZMod q.p) ≠ 0) :
    q ∈ roots f q.p := by
  apply complete
  intro hz
  have hz' := congrArg (fun g : (ZMod q.p)[X] => g.coeff f.natDegree) hz
  change (f.map (algebraMap ℤ (ZMod q.p))).coeff f.natDegree = (0 : (ZMod q.p)[X]).coeff f.natDegree at hz'
  rw [coeff_map, coeff_zero] at hz'
  exact h hz'

theorem printed_root_contract (f : ℤ[X]) (A : ℤ) (nb d H Delta D G V T : ℕ)
    (printed : T = ProbePrintedWindow.precision nb d H Delta D G V)
    (leading : f.leadingCoeff = A) (degree : f.natDegree ≤ d) (nonzero : A ≠ 0) (size : A.natAbs ≤ V) :
    (∀ q : Probe f, q.p ∈ Ioc (ProbePrintedWindow.xNat T/2) (ProbePrintedWindow.xNat T) → q ∈ roots f q.p) ∧
    (∀ p, (roots f p).length ≤ d) ∧ (∀ p, (roots f p).Nodup) ∧
    (∀ p q, q ∈ roots f p → q.p = p) := by
  have pg := ProbePrintedWindow.precision_ge nb d H Delta D G V
  rw [← printed] at pg
  obtain ⟨ten, _, _, _, _, _, _, bit⟩ := pg
  refine ⟨?_, fun p => (length_le_degree f p).trans degree, no_duplicates f, prime_label f⟩
  intro q qwin
  apply complete_of_leading_unit
  rw [leading]
  exact ProbePrintedArithmetic.int_unit_of_lt nonzero
    (size.trans_lt ((ProbePrintedWindow.smaller_than_window ten bit).trans (Finset.mem_Ioc.mp qwin).1))

end ProbeRootEnumeration

#print axioms ProbeRootEnumeration.complete_of_leading_unit
#print axioms ProbeRootEnumeration.length_le_degree
#print axioms ProbeRootEnumeration.printed_root_contract
