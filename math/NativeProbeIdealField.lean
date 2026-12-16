module

public import NativeProbeCappedDraw
public import NativeProbeFiniteSubsets
public import NativeProbeInitializedTuple
public import NativeProbeCheckedPopulation

@[expose] public section

/-! Astra 6.2. The returned tuple of one actual initialized field on
the capped independent prime/root-index tapes. -/
noncomputable section
namespace NativeProbeIdealField

open PrivateVirtualUniform NativeProbeFiniteCoupling NativeProbeRejectionTable
open NativeProbePrintedBudget NativeProbeInitializedTuple NativeProbeParameters
open NativeProbeKummer NativeInitializedField PublicFieldSquares ProbeExactLOTransfer
open SignedCertificates NumberField Polynomial Finset
open scoped NumberField Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 2048

private theorem price_by_bounds {A S : Type*} [Fintype A] [Nonempty A]
    [Fintype S] [Nonempty S] {k : ℕ} (draw : A→Option S) (Good : (Fin k→S)→Prop)
    {bad fail : ℝ}
    (equal : ∀q q',prob (fun t=>draw t=some q)=prob (fun t=>draw t=some q'))
    (bad_le : prob (fun q=>¬Good q)≤bad) (fail_le : prob (fun t=>draw t=none)≤fail) :
    prob (fun t : Fin k→A=>Bad Good (assemble (fun i=>draw (t i)))) ≤ bad+(k:ℝ)*fail := by
  have rate := NativeProbeRejectionTable.bad_price (I:=Fin k)
    (A:=fun _=>A) (S:=fun _=>S) (fun _=>draw) (fun _=>equal) Good
  have cap' : (∑ _ : Fin k,prob (fun t=>draw t=none)) ≤ (k:ℝ)*fail := by
    simp only [sum_const,Fintype.card_fin,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left fail_le (Nat.cast_nonneg _)
  exact prob_transfer_le (rate.trans (add_le_add (prob_transfer_le bad_le) cap'))

variable {N n : ℕ} (P : Proposal N n) (w : ℕ)

abbrev prec := NativeProbeParameters.precision P w
abbrev window := ProbePrintedWindow.xNat (prec P w)
abbrev count := printedCount N.size (n+2) (H P)
abbrev cap := proposalCap N.size (n+2) (prec P w) (count P)
abbrev roots := ProbeRootEnumeration.roots P.f
abbrev Population := ↥(pop P w)
abbrev Tuple := Fin (count P) → Population P w
abbrev Block := NativeProbeCappedDraw.Tape (window P w) (n+2) (cap P w)
abbrev Tape := Fin (count P) → Block P w

section Addresses
attribute [local irreducible] NativeProbeInitializedTuple.pop ProbePrintedWindow.xNat NativeProbeParameters.precision
theorem accepted (r : Population P w) :
    ∃ s ∈ ProbePopulation.trials (window P w) (n+2),
      ProbePopulation.proposal (roots P) s=some r.val := by
  obtain ⟨q,h⟩ := r
  exact @NativeProbeCheckedPopulation.accepted_address N n P w q h
end Addresses

def draw (t : Block P w) : Option (Population P w) :=
  NativeProbeCappedDraw.draw (roots P) (window P w) (n+2) (cap P w) t

def run (t : Tape P w) : Option (Tuple P w) := assemble (fun i=>draw P w (t i))

def Good (t : Tuple P w) : Prop := Usable P.beta P.f P.A (keep P) (fun i=>(t i).val)

structure Analytic (c : ℝ) (β : Option ProbeExceptionalMass.Zero) : Prop where
  odd : Odd (n+2)
  wide : ProbeEffectiveWindow.threshold c 2 ≤ prec P w
  stark : ∀ b : ProbeExceptionalMass.Zero, β=some b →
    1-(b:ℝ) < 1/(4*((n+2).factorial : ℝ)*Real.log ((NumberField.discr P.K).natAbs : ℝ)) →
    ∃ E : IntermediateField ℚ P.K, Module.finrank ℚ E=2
  lo : ∀ (u : P.Kˣ) [Fact (Irreducible (quadratic u))],
    (QuotientGroup.mk u : SquareClass P.K) ≠ 1 →
    (QuotientGroup.mk u : SquareClass P.K) ∈ Kept P →
    ∃ zero, EndpointErrors (K:=P.K) (L:=Extension u) c (prec P w) β zero

def acceptance : ℝ :=
  ((ProbeSamplerWeights.acceptedTrials (window P w) (n+2) (roots P)).card:ℝ)/
    (ProbePopulation.trials (window P w) (n+2)).card

theorem acceptance_lower {c : ℝ} (hc : 0<c) {β : Option ProbeExceptionalMass.Zero}
    (a : Analytic P w c β) :
    15/(32*((n+2:ℕ):ℝ)*((n+2).factorial:ℝ)*(prec P w:ℝ)^8) ≤ acceptance P w := by
  have nc := minus_one_class P a.odd
  letI : Fact (Irreducible (quadratic (-1:P.Kˣ))) := ⟨irreducible _ nc⟩
  obtain ⟨zero,hl⟩ := a.lo (-1:P.Kˣ) nc (minus_one_supported P)
  have hg := NativeProbeStarkBridge.stark_gap P a.odd β a.stark
  have lower := any_odd_field_acceptance P a.odd w hc a.wide β zero hg hl
  dsimp only at lower
  unfold acceptance NativeProbeInitializedSupply.accepted NativeProbeInitializedSupply.roots at *
  exact lower

theorem precision_pos : 0<prec P w := (by decide : 0<10).trans_le
  (ProbePrintedWindow.precision_ge N.size (n+2) (H P) (Delta P) (D P) (G P) (V P w)).1

theorem window_pos : 0<window P w := by unfold window ProbePrintedWindow.xNat; positivity

theorem blocks_live : Nonempty (Block P w) := by
  letI : Nonempty (NativeProbeStoppedLaw.Raw (window P w) (n+2)) :=
    NativeProbeStoppedLaw.raw_nonempty _ _ (window_pos P w) (by omega)
  infer_instance

theorem population_live {c : ℝ} (hc : 0<c) {β : Option ProbeExceptionalMass.Zero}
    (a : Analytic P w c β) : Nonempty (Population P w) := by
  obtain ⟨_,bound,unique,labels⟩ := NativeProbeParameters.roots P w
  have price := acceptance_lower P w hc a
  have p : (0:ℝ)<15/(32*((n+2:ℕ):ℝ)*((n+2).factorial:ℝ)*(prec P w:ℝ)^8) := by
    have hp := precision_pos P w
    positivity
  exact NativeProbeCappedDraw.accepted_live (roots P) (window P w) (n+2)
    (window_pos P w) (by omega) bound unique labels (p.trans_le price)

theorem capped_fail {c : ℝ} (hc : 0<c) {β : Option ProbeExceptionalMass.Zero}
    (a : Analytic P w c β) :
    prob (fun t : Block P w=>draw P w t=none) ≤ Real.exp (-(15/32)*(N.size:ℝ)^2) :=
  NativeProbeCappedDraw.printed_cap (roots P) (window P w) (n+2) (window_pos P w)
    (by omega) N.size (prec P w) (count P) (precision_pos P w) (acceptance_lower P w hc a)

private theorem finsetNonempty {A : Type*} (S : Finset A) (h : Nonempty (↥S)) : S.Nonempty := 
  h.elim (fun q=>⟨q.val,q.property⟩)

theorem good_count {c : ℝ} (hc : 0<c) {β : Option ProbeExceptionalMass.Zero}
    (a : Analytic P w c β) :
    prob (fun q : Tuple P w=>¬Good P w q) ≤ 1/(128*(N.size+1):ℝ) := by
  let test : (Fin (count P)→Probe P.f)→Prop := fun qs => ¬Usable P.beta P.f P.A (keep P) qs
  have non : (pop P w).Nonempty := finsetNonempty (pop P w) (population_live P w hc a)
  have price := printed_bad_tuples P w a.odd hc a.wide β a.stark a.lo
  have card := NativeProbeFiniteSubsets.tuple_price (pop P w) (count P) test non
    (128*(N.size+1)) (by omega)
  have link : 128*(N.size+1)*(@Finset.filter _ test (fun a=>Classical.propDecidable (test a)) (ProbeTuples.tuples (pop P w) (count P))).card ≤
    (ProbeTuples.tuples (pop P w) (count P)).card := by
    dsimp only at price
    convert price using 2
    all_goals
      first | rfl | (apply congrArg Finset.card; ext t; simp only [test,mem_filter])
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using! card link

theorem bad_price {c : ℝ} (hc : 0<c) {β : Option ProbeExceptionalMass.Zero}
    (a : Analytic P w c β) :
    prob (fun t : Tape P w=>Bad (Good P w) (run P w t)) ≤
       1/(128*(N.size+1):ℝ)+(count P:ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2) := by
  letI : Nonempty (Block P w) := blocks_live P w
  letI : Nonempty (Population P w) := population_live P w hc a
  obtain ⟨_,bound,unique,labels⟩ := NativeProbeParameters.roots P w
  have eq (q q' : Population P w) :
      prob (fun t : Block P w=>draw P w t=some q) = prob (fun t : Block P w=>draw P w t=some q') :=
    NativeProbeCappedDraw.draw_point (roots P) (window P w) (n+2) (cap P w) (window_pos P w)
      (by omega) bound unique labels q q'
  have rate := price_by_bounds (A:=Block P w) (S:=Population P w) (k:=count P)
    (draw P w) (Good P w) eq (good_count P w hc a) (capped_fail P w hc a)
  have rd : prob (fun t : Tape P w=>Bad (Good P w) (run P w t)) =
      prob (fun t : Tape P w=>Bad (Good P w) (assemble (fun i=>draw P w (t i)))) :=
    sameProb _ _ _ _ (fun _=>Iff.rfl)
  rw [rd]
  exact rate
end NativeProbeIdealField
