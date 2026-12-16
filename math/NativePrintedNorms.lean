module

public import NativePrintedExtras

@[expose] public section

/-! Astra 6.2. The shared norm entries count the exact physical norm
valuations, with the same multiplicities used by the continued row. -/
noncomputable section
namespace NativePrintedNorms

open NativePrintedExtras NativeInitializedField
open MainInternalRecognizedSearch (ledgerExponent)
open MainReturnedNormFactors (ValidNorm)
open scoped Classical
set_option maxHeartbeats 1200000

private theorem exponent_append (p : ℕ) (a b : SmallPart.Factors) :
    ledgerExponent p (a++b) = ledgerExponent p a + ledgerExponent p b := by
  simp only [ledgerExponent,List.map_append,List.sum_append]

private theorem exponent_join (p : ℕ) (z : List SmallPart.Factors) :
    ledgerExponent p z.flatten = (z.map (ledgerExponent p)).sum := by
  induction z with
  | nil => rfl
  | cons a as ih => simp only [List.flatten_cons,exponent_append,List.map_cons,List.sum_cons,ih]

private theorem exponent_scale (p m : ℕ) (xs : SmallPart.Factors) :
    ledgerExponent p (xs.map fun z => (z.1,m*z.2)) = m*ledgerExponent p xs := by
  induction xs with
  | nil => simp [ledgerExponent]
  | cons z xs ih =>
    simp only [ledgerExponent,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]
    by_cases h : z.1=p <;> simp [h]

theorem formula (ws : PrivateWordProduct.Records) {d : ℕ} (form : FieldIncidences.Form d)
    (p : ℕ) (known : ∀ w ∈ ws, ∀ a ∈ w.2, ValidNorm form a) :
    normExponent ws p =
      (ws.map fun w => w.1.2 * ((w.2.map fun a => (FieldIncidences.norm form a.point).factorization p).sum)).sum := by
  unfold normExponent normEntries
  change ledgerExponent p _ = _
  rw [exponent_join,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  change ledgerExponent p (List.map _ w.2).flatten = _
  rw [exponent_join,List.map_map]
  have contributions : (w.2.map fun a =>
      ledgerExponent p (a.algebraic.map (fun z => (z.1,w.1.2*z.2)))) =
      w.2.map (fun a => w.1.2 * (FieldIncidences.norm form a.point).factorization p) := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨_,_,Y,checked⟩ := known w hw a ha
    rw [exponent_scale,MainInternalRecognizedSearch.checkedExponent p Y _ _ checked]
  rw [show List.map ((ledgerExponent p) ∘ _) w.2 = _ from contributions, List.sum_map_mul_left]

end NativePrintedNorms
