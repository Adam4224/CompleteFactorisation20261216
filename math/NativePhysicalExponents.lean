module

public import NativeRetainedField
public import PrintedPublicMatrixLayout
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-! Astra 6.2. Numerical multiplicities and rational signed exponents in a
completed private row give its exact public ledger product. -/
noncomputable section
namespace NativePhysicalExponents

open NativeInitializedField NativeRetainedField
open FifthSignedSourceWord (RationalKey correction)
open FifthRationalLedger (fieldValue rationalValue evalAtom evalCorrection)
open PrintedPublicMatrixLayout (exponentVector entriesValue correctionValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {N n : ℕ} (P : Proposal N n)

def fieldPart (ws : PrivateWordProduct.Records) : ZMod N :=
  (ws.map (fun w => (fieldValue N P.Q P.r w.2)^w.1.2)).prod

def rationalPart (ws : PrivateWordProduct.Records) : ZMod N :=
  (ws.map (fun w => (rationalValue N P.Q w.2)^w.1.2)).prod

theorem split (ws : PrivateWordProduct.Records) :
    PrivateWordProduct.value N P.Q P.r ws = rationalPart P ws * fieldPart P ws := by
  induction ws with
  | nil => simp [PrivateWordProduct.value, rationalPart, fieldPart]
  | cons w ws ih =>
    simp only [PrivateWordProduct.value, rationalPart, fieldPart, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, mul_pow]
    ring

theorem field_indices (ws : PrivateWordProduct.Records) :
    (∏ i : RecordIndex ws, evalAtom N P.Q P.r (recordAtom ws i) ^ recordMultiplicity ws i) = fieldPart P ws := by
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma, fieldPart, ← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro k _
  simp only [recordAtom, recordMultiplicity, List.get_eq_getElem]
  unfold FifthRationalLedger.fieldValue
  rw [← Fin.prod_univ_fun_getElem ws[k.val].2 (evalAtom N P.Q P.r), Finset.prod_pow]

theorem field_ledger [NeZero N] {J : Type*} (ws : PrivateWordProduct.Records) (keep : ℕ → Prop)
    (p : J → SignedCertificates.Probe P.f) (units : PrivateWordProduct.units N P.Q P.r ws) :
    ((∏ i : RecordIndex ws, (problem P Finset.univ (recordAtom ws) keep p).x i ^
      (recordMultiplicity ws i : ℤ) : (ZMod N)ˣ) : ZMod N) = fieldPart P ws := by
  rw [← field_indices P, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  congr 1
  change (GuardedPublicDependency.unitOrOne
    ((raw P Finset.univ (recordAtom ws) keep p).atom i) : ZMod N) = _
  rw [eval_atom P, GuardedPublicDependency.unitOrOne_spec]
  exact units _ (List.get_mem _ ⟨_,i.1.isLt⟩) _ (List.get_mem _ ⟨_,i.2.isLt⟩)

def entries (field : ℕ) : PrivateWordProduct.Records → List (RationalKey × ℤ)
  | [] => []
  | w::ws => ((w.2.map fun a => (correction field a).map fun z => (z.1, (w.1.2:ℤ)*z.2)).flatten)
      ++ entries field ws

def sparse (field : ℕ) (ws : PrivateWordProduct.Records) := exponentVector (entries field ws)

private theorem value_append {G : Type*} [CommGroup G] (val : RationalKey → G)
    (a b : List (RationalKey × ℤ)) : entriesValue val (a ++ b) = entriesValue val a * entriesValue val b := by
  simp only [PrintedPublicMatrixLayout.entriesValue, List.map_append, List.prod_append]

private theorem value_mul {G : Type*} [CommGroup G] (val : RationalKey → G)
    (m : ℕ) (a : List (RationalKey × ℤ)) :
    entriesValue val (a.map fun z => (z.1, (m:ℤ)*z.2)) = (entriesValue val a)^m := by
  induction a with
  | nil => simp [entriesValue]
  | cons z tl ih =>
    simp only [entriesValue, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_pow, ← ih, mul_comm (m:ℤ), zpow_mul, zpow_natCast]

private theorem correction_entries (field : ℕ) (val : RationalKey→(ZMod N)ˣ)
    (sign : (val .sign : ZMod N) = -1) (denom : (val (.denominator field) : ZMod N) = P.Q)
    (W : MainInternalRequestLoop.Word) (primeVal : ∀ a ∈ W, ∀ pe ∈ a.rational,
      (val (.prime pe.1) : ZMod N) = pe.1) (m : ℕ) :
    ((entriesValue val ((W.map fun a => (correction field a).map fun z => (z.1, (m:ℤ)*z.2)).flatten) :
      (ZMod N)ˣ) : ZMod N) = (rationalValue N P.Q W)^m := by
  induction W with
  | nil => simp [entriesValue, rationalValue]
  | cons atom tail ih =>
    simp only [List.map_cons, List.flatten_cons, rationalValue, List.prod_cons]
    rw [value_append, Units.val_mul, value_mul, Units.val_pow_eq_pow_val, mul_pow,
      correctionValue val field P.Q atom sign denom (primeVal _ (List.mem_cons_self))]
    exact congrArg (fun y : ZMod N => evalCorrection N P.Q atom ^ m * y)
      (ih (fun a ha => primeVal a (List.mem_cons_of_mem _ ha)))

theorem rational_ledger (field : ℕ) (val : RationalKey→(ZMod N)ˣ)
    (sign : (val .sign : ZMod N) = -1) (denom : (val (.denominator field) : ZMod N) = P.Q)
    (ws : PrivateWordProduct.Records) (primeVal : ∀ w ∈ ws, ∀ a ∈ w.2, ∀ pe ∈ a.rational,
      (val (.prime pe.1) : ZMod N) = pe.1) (base : Finset RationalKey)
    (cover : (sparse field ws).support ⊆ base) :
    ((∏ k ∈ base, val k ^ sparse field ws k : (ZMod N)ˣ) : ZMod N) = rationalPart P ws := by
  rw [← Finsupp.prod_of_support_subset _ cover _ (fun k _ => zpow_zero (val k))]
  unfold sparse
  rw [PrintedPublicMatrixLayout.aggregateValue]
  clear cover base
  induction ws with
  | nil => simp [entries, entriesValue, rationalPart]
  | cons w ws ih =>
    simp only [entries, rationalPart, List.map_cons, List.prod_cons]
    rw [value_append, Units.val_mul, correction_entries P field val sign denom w.2
      (primeVal _ (List.mem_cons_self)), ih (fun y hy a ha pe hp =>
        primeVal y (List.mem_cons_of_mem _ hy) a ha pe hp)]
    rfl

end NativePhysicalExponents
