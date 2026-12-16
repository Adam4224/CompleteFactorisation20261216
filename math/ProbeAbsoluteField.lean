module

public import ProbeTowerSampler
public import NativeProbeIdealField
import all NativeProbeIdealField

@[expose] public section

/-! Astra 6.2. The capped probe tuple of an initialized field from the
two absolute prime-ideal estimates. One base zero is shared by every
supported square class in the same field. -/
noncomputable section
namespace ProbeAbsoluteField
open NativeInitializedField NativeProbeParameters NativeProbeKummer PublicFieldSquares
open PrivateVirtualUniform NativeProbeFiniteCoupling NativeProbeRejectionTable NativeProbePrintedBudget
open NativeProbeInitializedTuple NativeProbeIdealField NativeProbeKeptClasses
open SignedCertificates NumberField Polynomial Finset ProbeAbsoluteWindow
open private price_by_bounds finsetNonempty from NativeProbeIdealField
open scoped NumberField Classical BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2048

variable {N n : ℕ} (P : Proposal N n) (w : ℕ)
structure Source (c : ℝ) (β : Option ProbeExceptionalMass.Zero) : Prop where
  odd : Odd (n+2)
  wide : ProbeEffectiveWindow.threshold (c/2) 8≤prec P w
  base : Endpoints P.K c (prec P w) β
  stark : ∀b : ProbeExceptionalMass.Zero, β=some b →
    1-(b:ℝ)<1/(4*((n+2).factorial:ℝ)*Real.log ((NumberField.discr P.K).natAbs:ℝ)) →
    ∃E : IntermediateField ℚ P.K,Module.finrank ℚ E=2
  above : ∀ (u : P.Kˣ) [Fact (Irreducible (quadratic u))],
    (QuotientGroup.mk u : SquareClass P.K)≠1 → (QuotientGroup.mk u : SquareClass P.K)∈Kept P →
    ∃γ,Endpoints (Extension u) c (prec P w) γ ∧ CompatibleZeros (prec P w) β γ

theorem rates {c : ℝ} (hc : 0<c) {β} (s : Source P w c β) :
    15/(32*((n+2:ℕ):ℝ)*((n+2).factorial:ℝ)*(prec P w:ℝ)^8)≤acceptance P w ∧
    ∀z∈keptClasses P,3*((pop P w).filter (fun q=>¬ProbeClassTest.Hits P.beta P.A q z)).card≤
      2*(pop P w).card := by
  have gap:=NativeProbeStarkBridge.stark_gap P s.odd β s.stark
  constructor
  · have non:=minus_one_class P s.odd
    letI : Fact (Irreducible (quadratic (-1:P.Kˣ))):=⟨irreducible _ non⟩
    obtain ⟨γ,a,j⟩:=s.above (-1:P.Kˣ) non (minus_one_supported P)
    exact (ProbeTowerSampler.single_class_absolute P w _ non (minus_one_supported P)
      hc s.wide β γ s.base a j gap).2.2
  · intro z hz
    obtain ⟨mem,non⟩:=(mem_keptClasses P).mp hz
    obtain ⟨u,rfl⟩:=QuotientGroup.mk_surjective z
    letI : Fact (Irreducible (quadratic u)):=⟨irreducible u non⟩
    obtain ⟨γ,a,j⟩:=s.above u non mem
    exact miss_count P w _ (ProbeTowerSampler.single_class_absolute P w u non mem
      hc s.wide β γ s.base a j gap).2.1

theorem bad_price {c : ℝ} (hc : 0<c) {β} (s : Source P w c β) :
    prob (fun t : Tape P w=>Bad (Good P w) (run P w t))≤
      1/(128*(N.size+1):ℝ)+(count P:ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2) := by
  obtain ⟨price,density⟩:=rates P w hc s
  obtain ⟨_,bound,unique,labels⟩:=NativeProbeParameters.roots P w
  have ht:=precision_pos P w
  have ep : (0:ℝ)<15/(32*((n+2:ℕ):ℝ)*((n+2).factorial:ℝ)*(prec P w:ℝ)^8) := by positivity
  letI : Nonempty (Block P w):=blocks_live P w
  letI : Nonempty (Population P w):=NativeProbeCappedDraw.accepted_live (roots P) (window P w) (n+2)
    (window_pos P w) (by omega) bound unique labels (ep.trans_le price)
  let k:=count P
  let S:=pop P w
  let test:=(fun qs : Fin k→Probe P.f=>¬Usable P.beta P.f P.A (keep P) qs)
  have simultaneous:=ProbeTuples.simultaneous P.beta P.A (keep P) S (keptClasses P) k
    (fun z mem non=>(mem_keptClasses P).mpr ⟨mem,non⟩) density
  have many:=simultaneous.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (kept_card P).le))
  have printed:=NativeProbeTupleBudget.field_miss N.size (n+2) (H P) _ _ (by omega) many
  have ratio:=NativeProbeFiniteSubsets.tuple_price S k test (finsetNonempty S inferInstance)
    (128*(N.size+1)) (by omega)
  have small : prob (fun q : Tuple P w=>¬Good P w q)≤1/(128*(N.size+1):ℝ) := by
    have same : 128*(N.size+1)*(@Finset.filter _ test (fun a=>Classical.propDecidable (test a))
      (ProbeTuples.tuples S k)).card≤(ProbeTuples.tuples S k).card := by
      convert printed using 2
      all_goals first | rfl | (apply congrArg Finset.card;ext t;simp only [test,mem_filter])
    have denom : ((128*(N.size+1):ℕ):ℝ)=128*(N.size+1) := by push_cast;rfl
    exact (ratio same).trans_eq (congrArg (fun x : ℝ=>1/x) denom)
  have fail:=NativeProbeCappedDraw.printed_cap (roots P) (window P w) (n+2) (window_pos P w)
    (by omega) N.size (prec P w) (count P) ht price
  have eq (q q' : Population P w) : prob (fun t : Block P w=>draw P w t=some q)=
      prob (fun t : Block P w=>draw P w t=some q') :=
    NativeProbeCappedDraw.draw_point (roots P) (window P w) (n+2) (cap P w) (window_pos P w)
      (by omega) bound unique labels q q'
  have result:=price_by_bounds (A:=Block P w) (S:=Population P w) (k:=count P)
    (draw P w) (Good P w) eq small fail
  exact (sameProb _ _ _ _ (fun _=>Iff.rfl)).trans_le result

end ProbeAbsoluteField
set_option linter.hashCommand false in
#print axioms ProbeAbsoluteField.bad_price
