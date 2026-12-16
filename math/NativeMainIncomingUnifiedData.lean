module

public import NativeMainEarlyIncomingCount
public import NativeMainTopIncomingCount
public import MainCommonPrintedBase

@[expose] public section

/-! Astra 6.2. One physical main field family and one denominator-weighted
centre across all five actual routed incoming bands. -/
noncomputable section
namespace NativeMainIncomingUnifiedData
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeWeightedRoutedTail (numerator denominator)
open FifthIncomingPublic (markedMean)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 6800000
set_option maxRecDepth 17000

def coefficient (N : ℕ) (j : Fin 5) (q b : ℕ) : ℝ :=
  if j.val<3 then NativeMainIncomingDenominator.weight N j q b else NativeMainTopDenominator.density N q b

def scale (N : ℕ) (j : Fin 5) (s q : ℕ) : ℝ :=
  if j.val<3 then NativeMainEarlyIncomingCount.scale N j s q else NativeMainTopIncomingCount.scale N q (lowEdge s)

theorem upper {j : Fin 5} (h : ¬j.val<3) : route j=0 := by
  fin_cases j <;> norm_num at h <;> norm_num [route,Matrix.cons_val_succ]

def adapt {N n : ℕ} {G : Polynomial (ZMod 2)} (deg : n+2=mainDegree N)
    (A : FifthIncomingPublic.BaseFamily N n (M N) G) (mon : G.Monic) (irr : Irreducible G)
    (gd : G.natDegree=n+2) : OriginalMainLocalCount.BaseFamily N n := MainCommonPrintedBase.internal deg mon irr gd A

theorem checkedForm {N n Q r : ℕ} {G : Polynomial (ZMod 2)} (deg : n+2=mainDegree N)
    (A : FifthIncomingPublic.BaseFamily N n (M N) G) (mon : G.Monic) (irr : Irreducible G)
    (gd : G.natDegree=n+2) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) :
    OriginalMainLocalCount.fieldForm (adapt deg A mon irr gd) Q r=A.form Q r :=
  MainCommonPrintedBase.same deg mon irr gd A hQ hr

theorem sameSupport {d q M : ℕ} [NeZero q] (u : Sampler)
    (f g : ℕ→ℕ→FieldIncidences.Form d) (F G : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (eq : ∀Q∈fieldPrimes M,∀r∈offsets M,f Q r=g Q r)
    (val : ∀Q∈fieldPrimes M,∀r∈offsets M,∀t xs,F Q r t xs=G Q r t xs) :
    markedMean u M f F=markedMean u M g G := by
  unfold markedMean originalMean
  apply congrArg (fun x : ℝ=>x/envSize M)
  apply sum_congr rfl
  intro Q hQ
  apply sum_congr rfl
  intro r hr
  dsimp only
  rw [eq Q hQ r hr]
  apply congrArg (SamplerTransfer.vector u.mean d)
  funext xs
  apply sum_congr rfl
  intro t _
  rw [val Q hQ r hr t xs]

theorem exactScale (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s →
    ∀q : Incoming N,q.val≤childCeiling N j →
    scale N j s q.val=(∑b∈denominator (sourceWidth N j),coefficient N j q.val b)*
      (((numerator q.val (y N) (M N) (sourceWidth N j) (lowEdge s)).card:ℝ)/q.val.totient)/(M N:ℝ) := by
  filter_upwards [MainRoutedEarlyNormalization.densityRatio rh,MainRoutedTopOwn.topGeometry,
    NativeMainTopDenominator.calibrate rh] with N early top weights
  intro j s band q qY
  by_cases h : j.val<3
  · dsimp only [scale,coefficient]
    simp only [if_pos h]
    have p : 0<MainRoutedEarlyResidual.capDensity N j q.val := mul_pos NativeMainIncomingWeights.Cpos
      ((exp_pos _).trans_le (early j s q.val h band (incomingData q).1.pos qY).2.1)
    exact NativeMainEarlyIncomingCount.scaleIdentity p
  · have width := (top j (upper h)).1
    dsimp only [scale,coefficient]
    simp only [if_neg h]
    rw [width]
    exact NativeMainTopIncomingCount.scaleIdentity (weights q).1

end NativeMainIncomingUnifiedData
