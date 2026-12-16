module

public import RoutedSourceSignedProduct
public import RoutedPhysicalSearch

@[expose] public section

/-! Astra 6.2. The actual numerical reports and ordered children of
every printed source window preserve the signed private-tag identity. -/
noncomputable section
namespace RoutedExecutedSignedProduct
open Filter Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule
open MainInternalRequestLoop (Word)
open MainParentChildIncidences (tapeForm)
open FifthRationalLedger RoutedNumericalReports RoutedPhysicalSearch
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

theorem physical {N n : ℕ} [NeZero N] (A : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ)
    (bits : Addresses N j p Q r reserve) (W : Word)
    (prime : p.Prime) (ple : p≤2^topBits N) (rough : ∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N)
    (rle : rationalCutoff N≤2^topBits N) (pQ : p<Q) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (qU : IsUnit (Q:ZMod N))
    (returned : (RoutedPhysicalSearch.search N n A j p Q r xs bad reserve bits).2=.row W) :
    (∀ a∈W,IsUnit (evalAtom N Q r a)) ∧
    rationalValue N Q W*fieldValue N Q r W=(p:ZMod N) := by
  let f := OriginalMainLocalCount.fieldForm A Q r
  let R := FifthExecutedRecognition.internal N n Q r (tapeForm Q r f xs)
  let S := code N n p Q r j f xs bad
  have cont (h : Unit) (v : FifthPrintedStoppedSource.Point)
      (g : MainExecutedGateJoin.RatCoins N) (a : MainExecutedAlgebraicGate.Coins N)
      (alg : FifthPrintedGateWiring.Report) (cs : Children N Q r j) :
      S.cont h v g a alg cs = RoutedExecutedDescendants.run j R bad v alg.factors h cs := by
    cases h
    rfl
  have row : (RoutedSourceTransaction.run S (FifthPrintedStoppedSource.algebraicInverse reserve N)
      (FifthPrintedStoppedSource.rawInverse reserve N) bits ()).2=.row W := returned
  exact RoutedSourceSignedProduct.returnedProduct
    (N:=N) (n:=n) (p:=p) (Q:=Q) (r:=r) (F:=tapeForm Q r f xs)
    (H:=Unit) (GR:=MainExecutedGateJoin.RatCoins N) (GA:=MainExecutedAlgebraicGate.Coins N)
    j (FifthPrintedGateWiring.algebraicArgument n Q r f xs) S R bad cont
    (FifthPrintedStoppedSource.algebraicInverse reserve N) (FifthPrintedStoppedSource.rawInverse reserve N)
    () bits W prime ple rough rle pQ hQ hr qU row
/-- The printed tag supplies the size and phase-order guards in every window.
The sampling-prime unit is the separate modular setup check. -/
theorem onTag : ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) [NeZero N]
    (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ)
    (bits : Addresses N j p Q r reserve) (W : Word),
    Tagged N j p → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) → IsUnit (Q:ZMod N) →
    (RoutedPhysicalSearch.search N n A j p Q r xs bad reserve bits).2=.row W →
    (∀ a∈W,IsUnit (evalAtom N Q r a)) ∧
    rationalValue N Q W*fieldValue N Q r W=(p:ZMod N) := by
  filter_upwards [MainRoutedRational.actualGuards,MainRoutedSchedule.windowBounds] with N guards sizes
  intro n _ A j p Q r xs bad reserve bits W tag rough hQ hr qU returned
  obtain ⟨prime,s,band,octave⟩ := tag
  have sLe : s≤topBits N := by
    have a := (sizes j s band).2
    have b := mul_le_mul_of_nonneg_right (xfracRange j).2 (Nat.cast_nonneg _ : (0:ℝ)≤topBits N)
    exact_mod_cast (show (s:ℝ)≤topBits N by
      linarith only [a,b,(Nat.cast_nonneg _ : (0:ℝ)≤topBits N)])
  have pLe : p≤2^topBits N := (mem_Ioc.mp octave).2.trans
    (Nat.pow_le_pow_right (by decide) sLe)
  have bnd := guards j s band
  have ratLe : rationalCutoff N≤2^topBits N :=
    bnd.tagAboveSmooth.trans ((mem_Ioc.mp octave).1.le.trans pLe)
  have dyadic : 2^s≤2*MainRoutedRational.lowEdge s := by
    cases s <;> simp [MainRoutedRational.lowEdge,pow_succ,mul_comm]
  have pLtQ : p<Q := (((mem_Ioc.mp octave).2.trans dyadic).trans bnd.upperTag).trans_lt
    (fieldPrimeData hQ).2.1
  exact physical A j p Q r xs bad reserve bits W prime pLe rough ratLe pLtQ hQ hr qU returned
end RoutedExecutedSignedProduct
#print axioms RoutedExecutedSignedProduct.physical
#print axioms RoutedExecutedSignedProduct.onTag
