module

public import BitGenusDelignePolarization

@[expose] public section

/-! Absolute simplicity and the numerical theta argument. The normalization
of a component maps nontrivially to the surface. Its rational homology
image is invariant under a positive power of Frobenius. Adjunction and
intersection positivity then force one smooth reduced component. -/
noncomputable section
namespace BitGenusThetaSmooth
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceDualLattice LPPWeilBox LPPWeilRootPairing LPPTraceField
open scoped Classical IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ}

theorem simple [Fact p.Prime] (R : Regular p a b) (ord : ¬(p:ℤ)∣b)
    (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) {n : ℕ} (hn : 0 < n)
    (W : Submodule ℚ (CM p a b)) (ne : W ≠ ⊥)
    (stable : ∀ x ∈ W, rationalRoot p a b ^ n * x ∈ W) : W = ⊤ := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  let e : QuarticField p a b ≃ₐ[ℚ] CM p a b := quarticEquiv R.large R.box R.regular
  let S : Subalgebra ℚ (QuarticField p a b) := {
    carrier := {t | ∀ x ∈ W, e t * x ∈ W}
    add_mem' := by
      intro u v hu hv x hx
      rw [map_add,add_mul]
      exact W.add_mem (hu x hx) (hv x hx)
    mul_mem' := by
      intro u v hu hv x hx
      rw [map_mul,mul_assoc]
      exact hu _ (hv x hx)
    algebraMap_mem' := by
      intro r x hx
      rw [e.commutes,← Algebra.smul_def]
      exact W.smul_mem r hx }
  have le : Algebra.adjoin ℚ ({(pi p a b)^n} : Set (QuarticField p a b)) ≤ S := by
    apply Algebra.adjoin_le
    rintro t (rfl : t = _)
    change ∀ x ∈ W, e (pi p a b ^ n) * x ∈ W
    rw [map_pow,show e (pi p a b) = rationalRoot p a b from quarticEquivRoot R.large R.box R.regular]
    exact stable
  have gen := LPPWeilPrimitive.positivePowersGenerate Fact.out R.large R.box R.regular reg ord hn
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ (pi p a b ^ n)),gen] at le
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have nonzero : e.symm x ≠ 0 := fun h => nz (e.symm.injective (h.trans (map_zero e.symm).symm))
  apply top_unique
  intro y _
  have h : e.symm y / e.symm x ∈ S := le (show _ ∈ (⊤ : IntermediateField ℚ (QuarticField p a b)) from trivial)
  have mem : e (e.symm y / e.symm x) * x ∈ W := h x hx
  rw [show e (e.symm y / e.symm x) * x = y by
    apply e.symm.injective
    rw [map_mul,e.symm_apply_apply,div_mul_cancel₀ _ nonzero]] at mem
  exact mem

theorem genus [Fact p.Prime] (R : Regular p a b) (ord : ¬(p:ℤ)∣b)
    (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) {n g : ℕ} (hn : 0 < n)
    (u : (Fin (2*g) → ℚ) →ₗ[ℚ] CM p a b) (ne : u ≠ 0)
    (stable : ∀ x ∈ u.range, rationalRoot p a b ^ n * x ∈ u.range) : 2 ≤ g := by
  have full := simple R ord reg hn u.range (mt LinearMap.range_eq_bot.mp ne) stable
  have h := LinearMap.finrank_range_le u
  rw [full,finrank_top,Module.finrank_fin_fun,Module.finrank_eq_card_basis (rationalBasis (p:ℤ) a b),
    Fintype.card_fin] at h
  omega

/-- Numerical data of an effective divisor on a surface with trivial
canonical class. The defect is the difference between arithmetic genus
and the genus of the normalization. -/
structure Components (p : ℕ) (a b : ℤ) where
  count : ℕ
  mult : Fin count → ℕ
  positive : ∀ i, 0 < mult i
  g : Fin count → ℕ
  defect : Fin count → ℕ
  pairing : Fin count → Fin count → ℤ
  adjunction : ∀ i, pairing i i = 2 * ((g i : ℤ) + defect i) - 2
  proper : ∀ i j, i ≠ j → 0 ≤ pairing i j
  homology : ∀ i, (Fin (2 * g i) → ℚ) →ₗ[ℚ] CM p a b
  nonconstant : ∀ i, homology i ≠ 0
  defined : ∀ i, ∃ n : ℕ, 0 < n ∧
    ∀ x ∈ (homology i).range, rationalRoot p a b ^ n * x ∈ (homology i).range

namespace Components
variable (C : Components p a b)

def square : ℤ := ∑ i, ∑ j, (C.mult i : ℤ) * C.mult j * C.pairing i j

def SingleSmooth : Prop := ∃ i, (∀ j, j = i) ∧ C.mult i = 1 ∧ C.g i = 2 ∧ C.defect i = 0

theorem smooth [Fact p.Prime] (R : Regular p a b) (ord : ¬(p:ℤ)∣b)
    (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) (sq : C.square = 2) : C.SingleSmooth := by
  have ge (i) : 2 ≤ C.g i := by
    obtain ⟨n,hn,h⟩ := C.defined i
    exact genus R ord reg hn (C.homology i) (C.nonconstant i) h
  have diag (i) : 2 ≤ C.pairing i i := by rw [C.adjunction]; have := ge i; omega
  have nonneg (i j) : 0 ≤ C.pairing i j := by
    by_cases e : i = j
    · rw [e]; exact le_trans (by decide) (diag _)
    exact C.proper i j e
  have lower (i) : (2:ℤ) ≤ ∑ j, (C.mult i:ℤ) * C.mult j * C.pairing i j := by
    have m : 1 ≤ (C.mult i:ℤ) := by exact_mod_cast C.positive i
    have d := diag i
    apply le_trans _ (Finset.single_le_sum (f := fun j => (C.mult i:ℤ) * C.mult j * C.pairing i j)
      (fun j _ => mul_nonneg (by positivity) (nonneg i j)) (Finset.mem_univ i))
    simpa using mul_le_mul (mul_le_mul m m (by decide) (by omega)) d (by decide) (by positivity)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => lower i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← square,sq] at h
  have pos : 0 < C.count := by
    by_contra! h0
    have empty : (Finset.univ : Finset (Fin C.count)) = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun i _ => by have := i.isLt; omega)
    rw [square,empty,Finset.sum_empty] at sq
    contradiction
  let i : Fin C.count := ⟨0,pos⟩
  have uniq (j : Fin C.count) : j = i := Fin.ext (by have := j.isLt; change j.val = 0; omega)
  have one : Finset.univ = {i} := Finset.ext (fun j => by simp [uniq j])
  rw [square,one,Finset.sum_singleton,Finset.sum_singleton] at sq
  have m := C.positive i
  have d := diag i
  have eq : C.mult i = 1 := by
    by_contra bad
    have mm : 2 ≤ (C.mult i:ℤ) := by omega
    have big := mul_le_mul (mul_le_mul mm mm (by decide) (by omega)) d (by decide) (by positivity)
    omega
  rw [eq,Nat.cast_one,one_mul,one_mul,C.adjunction] at sq
  have g := ge i
  exact ⟨i,uniq,eq,by omega,by omega⟩

end Components
end BitGenusThetaSmooth
set_option linter.hashCommand false in
#print axioms BitGenusThetaSmooth.Components.smooth
