module

public import NativeProbeInitializedSupply
public import NativeProbeProposalPopulation
public import NativeProbeKeptClasses
public import NativeProbeTupleBudget
public import NativeProbeStarkBridge

@[expose] public section

/-! Astra 6.2. Simultaneous separation on the finite physical prime/root
index population of the actual initialized fields. -/
noncomputable section
namespace NativeProbeInitializedTuple

open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open NativeProbeProposalPopulation NativeProbeKeptClasses
open SignedCertificates Finset ProbePrintedWindow ProbeExactLOTransfer
open scoped NumberField Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 90000

variable {N n : ℕ} (P : Proposal N n)

def pop (w : ℕ) : Finset (Probe P.f) :=
  population (ProbeRootEnumeration.roots P.f) (xNat (NativeProbeParameters.precision P w)) (n+2)

theorem miss_count (w : ℕ) (c : SquareClass P.K)
    (estimate : 3*((NativeProbeInitializedSupply.accepted P w).filter
      (fun s => ∀ q : Probe P.f, ProbePopulation.proposal (ProbeRootEnumeration.roots P.f) s=some q →
        ¬ProbeClassTest.Hits P.beta P.A q c)).card ≤ 2*(NativeProbeInitializedSupply.accepted P w).card) :
    3*((pop P w).filter (fun q=>¬ProbeClassTest.Hits P.beta P.A q c)).card ≤ 2*(pop P w).card := by
  obtain ⟨_,bound,unique,labels⟩ := NativeProbeParameters.roots P w
  unfold pop
  unfold NativeProbeInitializedSupply.accepted NativeProbeInitializedSupply.roots at estimate
  generalize _hR : ProbeRootEnumeration.roots P.f = r at estimate bound unique labels ⊢
  generalize _hX : xNat (NativeProbeParameters.precision P w) = x at estimate ⊢
  have rated := @NativeProbeProposalPopulation.miss_price P.f r x (n+2)
    (fun q : Probe P.f => ¬ProbeClassTest.Hits P.beta P.A q c)
  unfold NativeProbeProposalPopulation.ok at rated
  convert (rated (by
    convert estimate using 2
    all_goals
      first | rfl | (apply congrArg Finset.card; ext t; simp only [mem_filter])
    ) bound unique labels) using 2
  all_goals
    first | rfl | (apply congrArg Finset.card; ext t; simp only [mem_filter])
theorem simultaneous (w k : ℕ) {c : ℝ} (hc : 0 < c)
    (wide : ProbeEffectiveWindow.threshold c 2 ≤ NativeProbeParameters.precision P w)
    (β : Option ProbeExceptionalMass.Zero)
    (Stark : ∀ b : ProbeExceptionalMass.Zero, β=some b →
      1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) ≤ 1-(b : ℝ))
    (LO : ∀ (u : P.Kˣ) [Fact (Irreducible (quadratic u))],
      (QuotientGroup.mk u : SquareClass P.K) ≠ 1 →
      (QuotientGroup.mk u : SquareClass P.K) ∈ Kept P →
      ∃ zero, EndpointErrors (K:=P.K) (L:=Extension u) c (NativeProbeParameters.precision P w) β zero) :
    3^k*((ProbeTuples.tuples (pop P w) k).filter
      (fun qs => ¬Usable P.beta P.f P.A (keep P) qs)).card ≤
        H P*2^k*(ProbeTuples.tuples (pop P w) k).card := by
  have density : ∀ z∈keptClasses P,
      3*((pop P w).filter (fun q=>¬ProbeClassTest.Hits P.beta P.A q z)).card ≤ 2*(pop P w).card := by
    intro z hz
    obtain ⟨mem,nz⟩ := (mem_keptClasses P).mp hz
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective z
    letI : Fact (Irreducible (quadratic u)) := ⟨irreducible u nz⟩
    obtain ⟨zero, analytic⟩ := LO u nz mem
    exact miss_count P w _ (NativeProbeInitializedSupply.single_class P w u nz mem hc wide β zero Stark analytic).2.1
  have h := ProbeTuples.simultaneous P.beta P.A (keep P) (pop P w) (keptClasses P) k
    (fun z mem non => (mem_keptClasses P).mpr ⟨mem,non⟩) density
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (kept_card P).le))

theorem printed_bad_tuples (w : ℕ) (odd : Odd (n+2)) {c : ℝ} (hc : 0 < c)
    (wide : ProbeEffectiveWindow.threshold c 2 ≤ NativeProbeParameters.precision P w)
    (β : Option ProbeExceptionalMass.Zero)
    (Stark : ∀ b : ProbeExceptionalMass.Zero, β=some b →
      1-(b:ℝ) < 1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) →
      ∃ E : IntermediateField ℚ P.K, Module.finrank ℚ E=2)
    (LO : ∀ (u : P.Kˣ) [Fact (Irreducible (quadratic u))],
      (QuotientGroup.mk u : SquareClass P.K) ≠ 1 →
      (QuotientGroup.mk u : SquareClass P.K) ∈ Kept P →
      ∃ zero, EndpointErrors (K:=P.K) (L:=Extension u) c (NativeProbeParameters.precision P w) β zero) :
    let k := NativeProbePrintedBudget.printedCount N.size (n+2) (H P)
    128*(N.size+1)*((ProbeTuples.tuples (pop P w) k).filter
      (fun qs => ¬Usable P.beta P.f P.A (keep P) qs)).card ≤
        (ProbeTuples.tuples (pop P w) k).card := by
  intro k
  have price := simultaneous P w k hc wide β (NativeProbeStarkBridge.stark_gap P odd β Stark) LO
  exact NativeProbeTupleBudget.field_miss N.size (n+2) (H P) _ _ (by omega) price

end NativeProbeInitializedTuple
