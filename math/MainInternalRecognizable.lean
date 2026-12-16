module

public import MainInternalChildren

@[expose] public section

/-! Astra 6.2. Clean internal numerical inputs have no exceptional
above-base prime divisor. This applies to all multiplicities before any
parity deletion and to labels carried unchanged across several levels. -/
noncomputable section
namespace MainInternalRecognizable
open Filter Real Finset FifthWindowCase FifthIncoming FifthIncomingNormalization
open OriginalMainLocalCount OriginalMainRootedResidual MainActualRecursiveMass MainActualRecursiveTree
open MainParentChildIncidences MainParentChildExchange MainInternalRational MainActualDescentDepth
open MainReciprocalChildSum FifthIncomingPublic
open scoped Classical Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

theorem passing {N n : ℕ} (A : BaseFamily N n) (h e p Q r : ℕ) (prime : p.Prime)
    (s : ZMod p) (xs : List (Option ℤ)) (pass : ¬failedTree A h e p Q r s xs) :
    ¬NumericalPrimeBands.bad p := by
  intro intrinsic
  apply pass
  induction h generalizing e with
  | zero => trivial
  | succ h ih =>
    by_cases carry : p≤2^step N e
    · simp only [failedTree,extend,if_pos carry]
      exact ih (step N e) (fun f=>pass (by simpa only [failedTree,extend,if_pos carry] using f))
    · simp only [failedTree,extend,if_neg carry,dif_pos prime]
      exact Or.inl (Or.inl intrinsic)

theorem divisors : ∀ᶠ N : ℕ in atTop,∀(e n p h : ℕ) (A : BaseFamily N n) (s : ZMod p),
    baseBits N≤e → e≤firstBits N → 0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),xs.length=n+2 →
    marked Q r (fieldForm A Q r) s xs →
    let θ:=printedTheta N e
    let V:=internalWidth N e
    let S:=carrier (y N) (M N) V Q r
    let Y:=2^step N e
    let F:=tapeForm Q r (fieldForm A Q r) xs
    let B:=failedTree A h (step N e)
    ∀ v∈DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
        (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs),
      ∀q : ℕ,q.Prime → 2^baseBits N<q → q∣FieldIncidences.norm F v/p → ¬NumericalPrimeBands.bad q := by
  filter_upwards [MainInternalChildren.point,printedStep,MainRoutedMarked.initialStep,
    MainRoutedMarked.earlyDecreases] with N point cut init dec
  intro e n p h A s lo hi pos comp rough Q hQ r hr xs len mark θ V S Y F B v hv q qp base divides
  have ca : v∈FieldIncidences.candidates F S Y p s.val := (mem_filter.mp hv).1
  simp only [FieldIncidences.candidates,FieldIncidences.parents,mem_filter] at ca
  have cap : q≤Y:=Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp ca.1.2.2.2 q qp divides)
  have e0 : firstBits N≤topBits N := by rw [←init]; exact dec 0 (by decide)
  have st : step N e≤e:=(cut e lo hi).2.2.1
  have qtop : q≤2^topBits N := cap.trans (Nat.pow_le_pow_right (by decide) (st.trans (hi.trans e0)))
  have child:=point e n p A s lo hi pos comp Q hQ r hr xs len mark B v hv q qp base cap divides
  rcases child with factor|good
  · exact (rough q qp qtop factor.2.2).elim
  · exact passing A h (step N e) q Q r qp _ xs good.2
end MainInternalRecognizable
#print axioms MainInternalRecognizable.divisors
