module

public import FastEllipticShortOrbits

@[expose] public section

/-! Astra 6.2. The two generator shapes of an actual affine Weierstrass
coordinate-ring isomorphism follow from intrinsic principal quotient lengths. -/
noncomputable section
namespace EllipticAffinePoleShape
open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial Polynomial.Bivariate
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

variable {K : Type*} [Field K]

def write (W : WeierstrassCurve.Affine K) (p q : K[X]) : W.CoordinateRing :=
  p • (1 : W.CoordinateRing) + q • mk W Y

abbrev x (W : WeierstrassCurve.Affine K) : W.CoordinateRing := write W X 0
abbrev y (W : WeierstrassCurve.Affine K) : W.CoordinateRing := write W 0 1

lemma x_nonzero (W : WeierstrassCurve.Affine K) : x W≠0 := by
  intro h
  exact X_ne_zero (smul_basis_eq_zero (W' := W) (p := X) (q := 0) h).1

lemma y_nonzero (W : WeierstrassCurve.Affine K) : y W≠0 := by
  intro h
  exact one_ne_zero (smul_basis_eq_zero (W' := W) (p := 0) (q := 1) h).2

lemma write_injective (W : WeierstrassCurve.Affine K) {a b c d : K[X]}
    (eq : write W a b=write W c d) : a=c ∧ b=d := by
  have h : write W a b-write W c d=0 := sub_eq_zero.mpr eq
  have e : write W (a-c) (b-d)=0 := by
    simpa only [write,sub_smul,sub_add_sub_comm] using h
  obtain ⟨first, second⟩ := smul_basis_eq_zero (W' := W) (p := a-c) (q := b-d) e
  exact ⟨sub_eq_zero.mp first,sub_eq_zero.mp second⟩

/-- Intrinsic length is functorial under an arbitrary algebra isomorphism. -/
def lengthAt (W : WeierstrassCurve.Affine K) (v : W.CoordinateRing) : ℕ :=
  Module.finrank K (W.CoordinateRing ⧸ Ideal.span ({v}:Set W.CoordinateRing))

lemma length_map {W T : WeierstrassCurve.Affine K}
    (f : W.CoordinateRing ≃ₐ[K] T.CoordinateRing) (z : W.CoordinateRing) :
    lengthAt T (f z)=lengthAt W z := by
  let I := Ideal.span ({z}:Set W.CoordinateRing)
  let J := Ideal.span ({f z}:Set T.CoordinateRing)
  have map : J=I.map (f : W.CoordinateRing→+*T.CoordinateRing) := by
    dsimp only [I,J]
    rw [Ideal.map_span,Set.image_singleton] <;> rfl
  exact (Ideal.quotientEquivAlg I J f map).toLinearEquiv.finrank_eq.symm

lemma length_norm {W : WeierstrassCurve.Affine K} {z : W.CoordinateRing} (h : z≠0) :
    lengthAt W z=(Algebra.norm K[X] z).natDegree :=
  finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) h

lemma length_x (W : WeierstrassCurve.Affine K) : lengthAt W (x W)=2 := by
  rw [length_norm (x_nonzero W)]
  apply natDegree_eq_of_degree_eq_some
  change (Algebra.norm K[X] (write W X 0)).degree=2
  simp only [write,degree_norm_smul_basis,degree_X,degree_zero,two_nsmul,WithBot.bot_add,max_bot_right]
  decide

lemma length_y (W : WeierstrassCurve.Affine K) : lengthAt W (y W)=3 := by
  rw [length_norm (y_nonzero W)]
  apply natDegree_eq_of_degree_eq_some
  change (Algebra.norm K[X] (write W 0 1)).degree=3
  simp only [write,degree_norm_smul_basis,degree_one,degree_zero,nsmul_zero,two_nsmul,zero_add,max_bot_left]
  decide

private lemma norm_degree_as_max (W : WeierstrassCurve.Affine K) (p q : K[X])
    {n : ℕ} (n0 : 0<n) (e : lengthAt W (write W p q)=n) (nz : write W p q≠0) :
    max (2 • p.degree) (2 • q.degree + 3)=(n:WithBot ℕ) := by
  rw [length_norm nz] at e
  have h : (Algebra.norm K[X] (write W p q)).degree=(n:WithBot ℕ) :=
    (degree_eq_iff_natDegree_eq_of_pos n0).mpr e
  rw [write,degree_norm_smul_basis] at h
  exact h

private lemma fieldPoly_small (p : K[X]) {n : ℕ}
    (h : 2 • p.degree≤(n:WithBot ℕ)) : 2*p.natDegree≤n := by
  by_cases z : p=0
  · simp [z]
  · rw [degree_eq_natDegree z] at h
    rw [two_nsmul] at h
    change ((p.natDegree+p.natDegree:ℕ):WithBot ℕ)≤_ at h
    have e : p.natDegree+p.natDegree≤n := WithBot.coe_le_coe.mp h
    omega

private lemma fieldPoly_small_plus (q : K[X]) (q0 : q≠0) {n : ℕ}
    (h : 2 • q.degree+3≤(n:WithBot ℕ)) : 2*q.natDegree+3≤n := by
  rw [degree_eq_natDegree q0] at h
  rw [two_nsmul] at h
  change ((q.natDegree+q.natDegree+3:ℕ):WithBot ℕ)≤_ at h
  have e : q.natDegree+q.natDegree+3≤n := WithBot.coe_le_coe.mp h
  omega

/-- An abstract affine algebra equivalence sends the abscissa to a nonzero
linear change of the actual abscissa. -/
theorem image_x {W T : WeierstrassCurve.Affine K}
    (f : W.CoordinateRing ≃ₐ[K] T.CoordinateRing) :
    ∃ k r : K,k≠0 ∧ f (x W)=write T (C k*X+C r) 0 := by
  obtain ⟨p,q,h⟩:=exists_smul_basis_eq (W' := T) (f (x W))
  change write T p q=f (x W) at h
  have lp : lengthAt T (write T p q)=2 := by rw [h,length_map,length_x]
  have nz : write T p q≠0 := by
    intro z
    apply x_nonzero W
    apply f.injective
    rw [map_zero,←h]
    exact z
  have d := norm_degree_as_max T p q (by decide : 0<2) lp nz
  have q0 : q=0 := by
    by_contra hn
    have b := (le_max_right (2 • p.degree) (2 • q.degree+3)).trans_eq d
    exact (by omega : ¬2*q.natDegree+3≤2) (fieldPoly_small_plus q hn b)
  subst q
  have p0 : p≠0 := by
    intro e
    rw [e] at nz
    exact nz (by simp [write])
  have dp : p.degree=1 := by
    rw [degree_zero] at d
    simp only [two_nsmul,WithBot.bot_add,max_bot_right,degree_eq_natDegree p0] at d
    have e : 2*p.natDegree=2 := by
      change ((p.natDegree+p.natDegree:ℕ):WithBot ℕ)=((2:ℕ):WithBot ℕ) at d
      have g : p.natDegree+p.natDegree=2 := WithBot.coe_inj.mp d
      omega
    rw [degree_eq_natDegree p0,show p.natDegree=1 by omega]
    rfl
  have kn : p.coeff 1≠0 := by
    have e := (degree_eq_iff_natDegree_eq_of_pos (by decide : 0<1)).mp dp
    rw [←e,←leadingCoeff]
    exact leadingCoeff_ne_zero.mpr p0
  refine ⟨p.coeff 1,p.coeff 0,kn,?_⟩
  rw [←h,←eq_X_add_C_of_degree_le_one dp.le]

/-- An abstract affine algebra equivalence sends the ordinate to a nonzero
multiple of the actual ordinate plus a linear function of the abscissa. -/
theorem image_y {W T : WeierstrassCurve.Affine K}
    (f : W.CoordinateRing ≃ₐ[K] T.CoordinateRing) :
    ∃ h j s : K,s≠0 ∧ f (y W)=write T (C h*X+C j) (C s) := by
  obtain ⟨p,q,h⟩:=exists_smul_basis_eq (W' := T) (f (y W))
  change write T p q=f (y W) at h
  have lp : lengthAt T (write T p q)=3 := by rw [h,length_map,length_y]
  have nz : write T p q≠0 := by
    intro z
    apply y_nonzero W
    apply f.injective
    rw [map_zero,←h]
    exact z
  have d := norm_degree_as_max T p q (by decide : 0<3) lp nz
  have q0 : q≠0 := by
    intro eq
    rw [eq,degree_zero] at d
    simp only [two_nsmul,WithBot.bot_add,max_bot_right] at d
    have p0 : p≠0 := by
      intro g
      rw [g,eq] at nz
      exact nz (by simp [write])
    rw [degree_eq_natDegree p0] at d
    have e : 2*p.natDegree=3 := by
      change ((p.natDegree+p.natDegree:ℕ):WithBot ℕ)=((3:ℕ):WithBot ℕ) at d
      have g : p.natDegree+p.natDegree=3 := WithBot.coe_inj.mp d
      omega
    omega
  have smallP := fieldPoly_small p ((le_max_left (2 • p.degree) (2 • q.degree+3)).trans_eq d)
  have smallQ := fieldPoly_small_plus q q0 ((le_max_right (2 • p.degree) (2 • q.degree+3)).trans_eq d)
  have pe := eq_X_add_C_of_natDegree_le_one (p:=p) (by omega)
  have qe := eq_C_of_natDegree_eq_zero (p:=q) (by omega)
  have s0 : q.coeff 0≠0 := by
    intro g
    exact q0 (qe.trans (by rw [g,C_0]))
  refine ⟨p.coeff 1,p.coeff 0,q.coeff 0,s0,?_⟩
  rw [←h,←pe,←qe]

end EllipticAffinePoleShape
set_option linter.hashCommand false in
#print axioms EllipticAffinePoleShape.image_x
set_option linter.hashCommand false in
#print axioms EllipticAffinePoleShape.image_y
