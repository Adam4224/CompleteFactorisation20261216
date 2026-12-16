module

public import BitGenusThetaCoordinates

@[expose] public section

/-! Normalize two overlapping formulas for the ordinate at the same
rational point. Each exceptional fibre is stable under Frobenius. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark Polynomial Module
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
variable {U k K : Type} [Field k] [Field K]

def branchPoly (a : Fin 5 → k) : k[X] :=
  (X - C (a 0)) * ((X - C (a 1)) * (X - C (a 2))) * (X - C (a 3)) * (X - C (a 4))

theorem branch_degree (a : Fin 5 → k) : (branchPoly a).natDegree = 5 := by
  unfold branchPoly
  repeat rw [natDegree_mul (by simp [X_sub_C_ne_zero]) (by simp [X_sub_C_ne_zero])]
  simp

variable {p : ℕ} {x : U → k} {i F : U → U} {j : k →+* K} {f : k[X]}

structure Piece (p : ℕ) (x : U → k) (i F : U → U) (j : k →+* K) (f : k[X]) (b : k) where
  y : U → K
  odd : ∀ u, y (i u) = - y u
  power : ∃ c : K, ∀ u, c * y (F u) = y u ^ p
  square : ∃ c : K, c ≠ 0 ∧ ∀ u, x u ≠ b → y u ^ 2 = c * j (f.eval (x u))

theorem Piece.normalize {b : k} (P : Piece p x i F j f b)
    {v : U} (fv : F v = v) (xv : x v ≠ b) (nv : f.eval (x v) ≠ 0) :
    ∃ y : U → K, (∀ u, y (i u) = -y u) ∧ (∀ u, y (F u) = y u ^ p) ∧
      ∀ u, x u ≠ b → y u ^ 2 = j (f.eval (x u) / f.eval (x v)) := by
  obtain ⟨c,hc,s⟩ := P.square
  obtain ⟨a,e⟩ := P.power
  have n : P.y v ≠ 0 := by
    intro h
    exact mul_ne_zero hc ((map_ne_zero_iff j j.injective).mpr nv)
      ((s v xv).symm.trans (by rw [h];simp))
  have atv := e v
  rw [fv] at atv
  have na : a ≠ 0 := fun h => pow_ne_zero p n (atv.symm.trans (by rw [h,zero_mul]))
  refine ⟨fun u => P.y u / P.y v, fun u => by simp only [P.odd,neg_div],fun u => ?_,fun u h => ?_⟩
  · rw [div_pow,← e,← atv,mul_div_mul_left _ _ na]
  rw [div_pow,s u h,s v xv,mul_div_mul_left _ _ hc,map_div₀]

theorem descend_square [IsAlgClosed k] (j : k →+* K) {a : k} {w : K}
    (h : w ^ 2 = j a) : ∃ t, j t = w := by
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  rw [← e,map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with u|u
  · exact ⟨t,u.symm⟩
  · exact ⟨-t,by rw [map_neg,← u]⟩

theorem patch [IsAlgClosed k] {a b : k} (ab : a ≠ b) (hi : ∀ u, x (i u) = x u)
    (hf : ∀ u, x (F u) = a ↔ x u = a)
    (A : Piece p x i F j f a) (B : Piece p x i F j f b)
    {v : U} (fv : F v = v) (va : x v ≠ a) (vb : x v ≠ b) (nv : f.eval (x v) ≠ 0) :
    ∃ y : U → k, (∀ u, y (i u) = -y u) ∧ (∀ u, y (F u) = y u ^ p) ∧
      ∀ u, y u ^ 2 = f.eval (x u) / f.eval (x v) := by
  obtain ⟨g,gi,gf,gs⟩ := A.normalize fv va nv
  obtain ⟨h,hi',hf',hs⟩ := B.normalize fv vb nv
  let w := fun u => if x u = a then h u else g u
  have s (u) : w u ^ 2 = j (f.eval (x u) / f.eval (x v)) := by
    unfold w
    split
    · next e => exact hs u (e ▸ ab)
    · next e => exact gs _ e
  choose y e using fun u => descend_square j (s u)
  refine ⟨y,fun u => j.injective ?_,fun u => j.injective ?_,fun u => j.injective ?_⟩
  · rw [map_neg,e,e]
    simp only [w,hi,gi,hi']
    split <;> rfl
  · rw [map_pow,e,e]
    simp only [w,hf,gf,hf']
    split <;> rfl
  rw [map_pow,e,s]

end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.patch
