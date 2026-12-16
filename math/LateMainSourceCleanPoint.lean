module

public import LateMainSourceMeanFloor

@[expose] public section

/-! Astra 6.2. Passing the print's own count and both clean thresholds
on the original or accepted late-main source fibre. -/
noncomputable section
namespace LateMainSourceCleanPoint
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Tagged)
open NativeLateMainOwnMean (coefficients)
open NativeLateMainOwnRare (rare deficient)
open NativeLateMainFixedCount (centre observed potential ordinary)
open FifthIncomingPublic (BaseFamily)
open MainPrivateGenusLimit (Rough)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open PhysicalAcceptedMoments (accept)
open LateMainSourceIncidence (lostPoints)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 9200000
set_option maxRecDepth 22000

abbrev Bad {ι : Type*} (q : ι→ℕ) := ∀l,ℕ→ℕ→ZMod (q l)→List (Option ℤ)→Prop

def localMean {N n : ℕ} [NeZero N] (retained : Bool) (k : ℕ) (i : Fin 5) (p Q r : ℕ)
    (large : 64≤N.size) (f : FieldIncidences.Form (n+2)) : ℝ :=
  let P:=coefficients k N n large
  let K:=if retained then conditioned P (accept (N:=N) Q r f) else P
  K.mean (observed (N:=N) k i p Q r f)

def ownBad {N n : ℕ} [NeZero N] (retained : Bool) (k : ℕ) (i : Fin 5) (p Q r : ℕ)
    (large : 64≤N.size) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  rare k N i p Q r ∨ NativeLateMainOwnRealizedTail.failure (N:=N) retained k i p Q r large f xs

def clean {ι : Type*} (q : ι→ℕ) (bad : Bad q) (k N n : ℕ) (i : Fin 5)
    (p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    Finset (ℕ×ℕ) :=
  ordinary k N i p Q r f xs \ lostPoints q bad k N n i p Q r f xs

def fails {ι : Type*} (q : ι→ℕ) (bad : Bad q) {N n : ℕ} [NeZero N] (retained : Bool)
    (k : ℕ) (i : Fin 5) (p Q r : ℕ) (large : 64≤N.size) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : Prop :=
  let C:=((clean q bad k N n i p Q r f xs).card:ℝ)
  ownBad (N:=N) retained k i p Q r large f xs ∨
    C<localMean (N:=N) retained k i p Q r large f/4 ∨ C<observed (N:=N) k i p Q r f xs/2

def charge : ℝ := 32/lowerConstant

theorem charge_pos : 0<charge := div_pos (by norm_num) lowerConstant_pos

theorem perTag {ι : Type*} (q : ι→ℕ) (bad : Bad q) {k N n : ℕ} [NeZero N] (retained : Bool)
    (i : Fin 5) (p Q r : ℕ) (large : 64≤N.size) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (cp : 0<centre k N i p)
    (meanFloor : IsUnit (Q:ZMod N) → ¬deficient k N i p Q r →
      (lowerConstant/8)*centre k N i p≤localMean (N:=N) retained k i p Q r large f) :
    (if fails q bad (N:=N) retained k i p Q r large f xs then (1:ℝ) else 0)≤
    (if ownBad (N:=N) retained k i p Q r large f xs then 1 else 0)+
      charge*((if IsUnit (Q:ZMod N) then ((lostPoints q bad k N n i p Q r f xs).card:ℝ) else 0)/
        centre k N i p) := by
  let Z:=ordinary k N i p Q r f xs
  let L:=lostPoints q bad k N n i p Q r f xs
  let C:=clean q bad k N n i p Q r f xs
  let μ:=localMean (N:=N) retained k i p Q r large f
  let z:=observed (N:=N) k i p Q r f xs
  let c:=centre k N i p
  change (if _ then (1:ℝ) else 0)≤(if _ then 1 else 0)+charge*((if IsUnit (Q:ZMod N) then (L.card:ℝ) else 0)/c)
  have paid0 : 0≤charge*((if IsUnit (Q:ZMod N) then (L.card:ℝ) else 0)/c) :=
    mul_nonneg charge_pos.le (div_nonneg (by split <;> positivity) cp.le)
  by_cases own : ownBad (N:=N) retained k i p Q r large f xs
  · have all : fails q bad (N:=N) retained k i p Q r large f xs := Or.inl own
    rw [if_pos own,if_pos all]
    linarith only [paid0]
  · rw [if_neg own,zero_add]
    have unit : IsUnit (Q:ZMod N) := Classical.not_not.mp (fun u=>own (Or.inl (Or.inl u)))
    have enough : ¬deficient k N i p Q r := fun d=>own (Or.inl (Or.inr d))
    have pass : |z-μ|≤μ/2 := by
      have h : ¬ NativeLateMainOwnRealizedTail.failure (N:=N) retained k i p Q r large f xs :=
        fun x=>own (Or.inr x)
      exact le_of_not_gt (fun t=>h (Or.inr (show (1/2:ℝ)*μ < |z-μ| by linarith only [t])))
    have zEq : z=(Z.card:ℝ) := by simp only [z,Z,observed,potential,if_pos unit]
    have part : (C.card:ℝ)+(L.card:ℝ)=(Z.card:ℝ) := by
      have sub : L⊆Z := fun v hv=>(mem_filter.mp hv).1
      exact_mod_cast (card_sdiff_add_card_eq_card sub)
    by_cases fail : fails q bad (N:=N) retained k i p Q r large f xs
    · have loss : μ/4≤(L.card:ℝ) := by
        have h : (C.card:ℝ)<μ/4 ∨ (C.card:ℝ)<z/2 := fail.resolve_left own
        have lower := (abs_le.mp pass).1
        rcases h with h|h <;> linarith only [lower,h,part,zEq]
      have bound : lowerConstant/32*c≤(L.card:ℝ) := by
        have fl := meanFloor unit enough
        linarith only [fl,loss]
      have x := mul_le_mul_of_nonneg_left bound charge_pos.le
      have e : charge*(lowerConstant/32*c)=c := by
        unfold charge
        field_simp [lowerConstant_pos.ne'] <;> ring
      rw [e] at x
      rw [if_pos fail,if_pos unit,←mul_div_assoc]
      exact (le_div_iff₀ cp).mpr (by simpa only [one_mul] using x)
    · rw [if_neg fail]
      exact paid0

end LateMainSourceCleanPoint
set_option linter.hashCommand false in
#print axioms LateMainSourceCleanPoint.perTag
