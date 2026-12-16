module

public import NativeLateMainOwn
public import Batteries.Tactic.OpenPrivate
public import MainRoutedEarlyNormalization
import all MainRoutedEarlyNormalization

@[expose] public section

/-! Astra 6.2. Across a complete rational prime octave the actual
rounded late-source cofactor populations have a uniform ratio. -/
noncomputable section
namespace LateMainSourceRationalCompare
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule (sourceWidth)
open NativeLateMainOwn (index)
open FifthOwnRationalPopulation
open private topCompare from MainRoutedEarlyNormalization
open scoped Classical Topology
set_option maxHeartbeats 4900000
set_option maxRecDepth 14500

def reference (k N : ℕ) (i : Fin 5) (p : ℕ) : ℝ :=
  FifthOwnRationalPopulation.reference (rationalCutoff N) (fieldHeight N) (sourceWidth k N i) p

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s p p' : ℕ),Bands N i s →
      p∈sourcePrimes (lowEdge s) → p'∈sourcePrimes (lowEdge s) →
      reference k N i p≤64*reference k N i p' := by
  obtain ⟨umin,h⟩ := eventually_atTop.mp
    ((MainRoutedTopNormalization.prefixCompare rh).and (numeratorFromRH rh))
  filter_upwards [NativeLateMainOwn.ownInputs late,MainRoutedTopNormalization.bandTags,
    scaleTop.eventually_ge_atTop (4096*umin)] with N inp tags big
  intro i s p p' band hp hp'
  have atTag := (tags i s band).2
  have a := inp i p (atTag p hp).1
  have b := inp i p' (atTag p' hp').1
  obtain ⟨_,_,e64,_,_,_,_,_,ul,_,uy,yu,eq,_,_⟩ := a
  obtain ⟨_,_,_,_,xp',_,_,_,ul',_,uy',yu',eq',_,_⟩ := b
  have lo : umin≤ index k N i p := by linarith only [big,ul]
  have lo' : umin≤ index k N i p' := by linarith only [big,ul']
  let V := sourceWidth k N i
  let M := fieldHeight N
  let y := rationalCutoff N
  let X := tops M V p
  let X' := tops M V p'
  have bound : SmoothRatios.Ψ y X≤8*SmoothRatios.Ψ y X' := by
    by_cases order : X'≤X
    · exact (h _ lo).1 (rationalBits N) X X' e64 (Nat.succ_le_iff.mp xp')
        order (topCompare hp hp' xp') uy yu eq
    · have le : SmoothRatios.Ψ y X≤SmoothRatios.Ψ y X' := by
        unfold SmoothRatios.Ψ
        exact Nat.cast_le.mpr (card_le_card (fun n hn =>
          Nat.mem_smoothNumbersUpTo.mpr ⟨(Nat.mem_smoothNumbersUpTo.mp hn).1.trans
            (Nat.floor_mono (Nat.cast_le.mpr (le_of_not_ge order))),
            (Nat.mem_smoothNumbersUpTo.mp hn).2⟩))
      have pos : 0<SmoothRatios.Ψ y X' :=
        SmoothRatios.positive (Nat.one_le_cast.mpr xp')
      linarith only [le,pos]
  have ref := (h _ lo).2 (rationalBits N) M V p e64 uy yu eq
  have ref' := (h _ lo').2 (rationalBits N) M V p' e64 uy' yu' eq'
  have cap : ((nums y M V p).card:ℝ)≤64*(nums y M V p').card := by
    have hi : ((nums y M V p).card:ℝ)≤SmoothRatios.Ψ y X := ref.2
    have low : SmoothRatios.Ψ y X'/8≤(nums y M V p').card := ref'.1
    linarith only [bound,hi,low]
  unfold reference FifthOwnRationalPopulation.reference
  convert div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (dens V).card))
    (Nat.cast_nonneg M) using 1
  ring

end LateMainSourceRationalCompare
set_option linter.hashCommand false in
#print axioms LateMainSourceRationalCompare.actual
