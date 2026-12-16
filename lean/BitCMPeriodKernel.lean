module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

/-! Multiplication by the second period splits the lattice into p cosets.
The first coordinate of the image determines the coset by Euclidean division. -/
noncomputable section
namespace BitCMPeriodKernel

private def coords {p : ℕ} (t : ℕ) (x : Fin p × ℤ × ℤ) : ℤ × ℤ :=
  (-(x.1.val + (p : ℤ)*x.2.2), x.2.1 + (t : ℤ)*x.2.2)

private theorem bijective {p : ℕ} (hp : 0 < p) (t : ℕ) :
    Function.Bijective (coords (p := p) t) := by
  have pos : 0 < (p : ℤ) := by exact_mod_cast hp
  have recover (i : Fin p) (n : ℤ) :
      ((i.val : ℤ) + p*n) / p = n ∧ ((i.val : ℤ) + p*n) % p = i.val :=
    (Int.ediv_emod_unique pos).mpr ⟨rfl, by positivity, by exact_mod_cast i.isLt⟩
  constructor
  · rintro ⟨i,m,n⟩ ⟨j,r,s⟩ eq
    simp only [coords, Prod.mk.injEq, neg_inj] at eq
    have h := recover i n
    rw [eq.1] at h
    have ns := h.1.symm.trans (recover j s).1
    have ij : i = j := Fin.ext (by exact_mod_cast h.2.symm.trans (recover j s).2)
    subst s
    have mr := add_right_cancel eq.2
    rw [ij, mr]
  · rintro ⟨a,b⟩
    have lo := Int.emod_nonneg (-a) pos.ne'
    have hi := Int.emod_lt_of_pos (-a) pos
    let i : Fin p := ⟨(-a % (p : ℤ)).toNat, by omega⟩
    have val : (i.val : ℤ) = -a % (p : ℤ) := Int.toNat_of_nonneg lo
    refine ⟨(i, b - (t : ℤ)*(-a/p), -a/p), ?_⟩
    simp only [coords, val, Int.emod_add_mul_ediv, neg_neg, sub_add_cancel]

set_option maxHeartbeats 1000000 in
theorem cover {p t : ℕ} [NeZero p] (hp : p.Prime) (L : PeriodPair) (one : L.ω₁ = 1)
    (α : ℂ) (two : L.ω₂ = α) (quad : α^2 = (t : ℂ)*α - p) :
    ∃ u : Fin p → ℂ, u 0 = 0 ∧ (∀ i, u (-i) = -u i ∨ u (-i) + u i ∈ L.lattice) ∧
      (∀ i, i ≠ 0 → u i ∉ L.lattice) ∧
      ∃ e : (Fin p × L.lattice) ≃ L.lattice, ∀ i l, (e (i,l) : ℂ) = α * (l.val - u i) := by
  have nz : α ≠ 0 := by
    rw [← two, ← L.basis_one]
    exact L.basis.ne_zero _
  let u : Fin p → ℂ := fun i => (i.val : ℂ)/α
  have uz : u 0 = 0 := by simp [u]
  let E := L.latticeEquivProd.toEquiv
  let e : (Fin p × L.lattice) ≃ L.lattice :=
    ((Equiv.prodCongr (Equiv.refl (Fin p)) E).trans
      (Equiv.ofBijective (coords t) (bijective hp.pos t))).trans E.symm
  have image (i : Fin p) (l : L.lattice) : (e (i,l) : ℂ) = α * (l.val - u i) := by
    change (L.latticeEquivProd.symm (coords t (i, L.latticeEquivProd l))).val = _
    have rep := L.latticeEquiv_symm_apply (L.latticeEquivProd l)
    rw [LinearEquiv.symm_apply_apply] at rep
    rw [L.latticeEquiv_symm_apply, rep, one, two]
    dsimp only [coords, u]
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ nz]
    linear_combination -((L.latticeEquivProd l).2 : ℂ) * quad
  refine ⟨u, uz, ?_, ?_, e, image⟩
  · intro i
    by_cases hi : i = 0
    · left; simp [hi, uz]
    right
    apply PeriodPair.mem_lattice.mpr
    refine ⟨t, -1, ?_⟩
    simp only [u, Fin.val_neg, hi, ↓reduceIte, Nat.cast_sub i.isLt.le, one, two]
    push_cast
    rw [← add_div, sub_add_cancel, eq_div_iff nz]
    linear_combination -quad
  · intro i hi mem
    have eq : e (i, ⟨u i, mem⟩) = e (0, 0) := by
      apply Subtype.ext
      rw [image, image, uz]
      simp
    exact hi (congrArg Prod.fst (e.injective eq))

end BitCMPeriodKernel

set_option linter.hashCommand false in
#print axioms BitCMPeriodKernel.cover
