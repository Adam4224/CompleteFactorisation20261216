module

public import BitYPreScalarCost
public import BitYPreRoot

@[expose] public section

/-! The numerical cutoff uses a binary size, a product, one square root
and an exact-square test. Its visit bound is polynomial in the input width. -/
namespace BitYPre

open BitXCode BitYCost GuardedCantorRecognition
open BitYArithmetic (powCost powStepCost size_mul size_pow)
open BitYMetadata (rootFee rootStep sqrt_counted)

theorem size_apply {A ρ : T} {a p : ℕ} (h : Within A ρ (num a) p) :
    Within (.app sizeCode A) ρ (num a.size) (p+38*a.size+6) := by
  obtain ⟨i,w,e⟩ := h
  obtain ⟨c,le,ev⟩ := BitYArithmetic.size_counted e
  exact ⟨c,by omega,ev⟩

def cutoffBitsCost (w : ℕ) : ℕ := rootFee (2*w)+2*powStepCost (4*w+1)+330*w+128*(w+1)*(w+1)+400

theorem cutoff_bits_counted {A ρ : T} {a w p : ℕ} (width : a.size≤w) (h : Within A ρ (num a) p) :
    Within (.app YPrograms.code.GuardedCantorRecognition.cutoffBits A) ρ (num (cutoffBits a))
      (p+cutoffBitsCost w) := by
  let rad := a.size * a.size.size
  let s := rad.sqrt
  let body := T.branch (.app (.app eqCode (.app (.app powCode (index 0)) (.literal (num 2)))) (index 1))
    (.app (.app addCode (index 0)) (.literal (num 1))) (index 0)
  let middle := T.app (.lam body) (.app sqrtCode (index 0))
  let square := T.app (.app mulCode (.app sizeCode (index 0))) (.app sizeCode (.app sizeCode (index 0)))
  let first := T.app (.lam middle) square
  let e₁ := T.pair (num a) (.pair first ρ)
  let e₂ := T.pair (num rad) (.pair middle e₁)
  let e₃ := T.pair (num s) (.pair body e₂)
  have an : Within (index 0) e₁ (num a) 2 := indexed 0 rfl
  have prod := mul_apply (size_apply an) (size_apply (size_apply an))
  have sz : a.size.size ≤ w := (size_self a.size).trans width
  have zz : a.size.size.size ≤ w := (size_self a.size.size).trans sz
  have mult : a.size.size*(64*a.size.size.size+60) ≤ 128*(w+1)*(w+1) := by
    calc
      _ ≤ w*(64*w+60) := by gcongr
      _ ≤ 128*(w+1)*(w+1) := by nlinarith
  have v₁ : Within square e₁ (num rad) (128*(w+1)*(w+1)+130*w+60) := prod.mono (by omega)
  have sr : rad.size ≤ 2*w := (size_mul _ _).trans (by omega)
  have ss : s.size ≤ 2*w := (Nat.size_le_size (Nat.sqrt_le_self rad)).trans sr
  have root : Within (.app sqrtCode (index 0)) e₂ (num s) (rootFee (2*w)+4) := by
    have h := sqrt_counted (indexed 0 (show ((fun t : T => t.right.right)^[0] e₂).left = num rad by rfl))
    have bb : rootFee rad.size ≤ rootFee (2*w) := by unfold rootFee rootStep; gcongr
    exact h.mono (by omega)
  have ss₀ : Within (index 0) e₃ (num s) 2 := indexed 0 rfl
  have rr₁ : Within (index 1) e₃ (num rad) 4 := indexed 1 rfl
  have pw : powCost s 2 ≤ 2*powStepCost (4*w+1)+18 :=
    pow_cap (by decide) (max_le (by omega) ((size_pow s 2).trans (by omega)))
  have eq := eq_apply (pow_apply ss₀ (Within.literal (y := num 2))) rr₁
  have step : Within body e₃ (num (if s^2=rad then s else s+1)) (2*powStepCost (4*w+1)+200*w+300) := by
    have inc := add_apply ss₀ (Within.literal (y := num 1))
    have one : (1:ℕ).size=1 := by decide
    by_cases he : s^2=rad
    · rw [decide_eq_true he] at eq
      rw [ite_eq_left he]
      exact (Within.yes eq ss₀).mono (by omega)
    · rw [decide_eq_false he] at eq
      rw [ite_eq_right he]
      exact (Within.no eq inc).mono (by rw [one]; omega)
  change Within (.app (.lam first) A) ρ _ _
  have pref := Within.app Within.lam h (Within.app Within.lam v₁ (Within.app Within.lam root step))
  exact pref.mono (by unfold cutoffBitsCost; omega)

end BitYPre
