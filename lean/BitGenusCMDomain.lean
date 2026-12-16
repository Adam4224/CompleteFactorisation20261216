module

public import BitGenusCMIrreducible

@[expose] public section

/-! The homogeneous coordinate functions on the parametrizing group have no zero divisors. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

variable {W : G → I → K} {D : Model W} {d : ℕ} {f g : (I → K) → K}


variable {J : Type} {U : G → J → K}
open MvPolynomial

def Generated (W : G → I → K) (U : G → J → K) :=
  ∀ i, ∃ p : MvPolynomial J K, ∀ x, W x i = eval (U x) p

omit [AddCommGroup G] in
theorem Generated.poly (r : Generated W U) (h : Poly f) :
    ∃ p : MvPolynomial J K, ∀ x, f (W x) = eval (U x) p := by
  induction h with
  | const a => exact ⟨C a,fun x => (eval_C _).symm⟩
  | coord i => exact r i
  | add _ _ u v =>
    obtain ⟨p,b⟩ := u
    obtain ⟨q,c⟩ := v
    exact ⟨p+q,fun x => by simp only [map_add,b,c]⟩
  | mul _ _ u v =>
    obtain ⟨p,b⟩ := u
    obtain ⟨q,c⟩ := v
    exact ⟨p*q,fun x => by simp only [map_mul,b,c]⟩

theorem Model.actual (D : Model W) (x y : G) :
    ∃ j c, c ≠ (0:K) ∧ D.col j (W x) (W y) = c • W (x+y) := by
  obtain ⟨j,hj⟩ := D.complete (D.param x) (D.param y)
  obtain ⟨a,_,ha⟩ := norm_spec (W x)
  obtain ⟨b,_,hb⟩ := norm_spec (W y)
  obtain ⟨c,e⟩ := D.law j 1 1 x y
  simp only [one_smul] at e
  refine ⟨j,c,fun h => hj ?_,e⟩
  change D.col j (norm _) (norm _) = 0
  rw [ha,hb,D.scale,e,h,zero_smul,smul_zero]

theorem Model.stable (D : Model W) (r : Generated W U) (h : Form d f) :
    ClosedSet.Stable U {x | f (W x) = 0} := by
  intro y x hx
  obtain ⟨j,c,hc,v⟩ := D.actual x y
  obtain ⟨p,hp⟩ := r.poly (h.poly.comp (D.poly Map.id (Map.const (W y)) j))
  refine ⟨p,ClosedSet.mem.mpr ?_,?_⟩
  · intro z hz
    obtain ⟨a,e⟩ := D.law j 1 1 z y
    simp only [one_smul] at e
    change f (W (z+y)) = 0 at hz
    rw [← hp,e,h.scale,hz,mul_zero]
  · rw [← hp,v,h.scale]
    exact mul_ne_zero (pow_ne_zero _ hc) hx

def Domain (W : G → I → K) :=
  ∀ {n m} {f g : (I → K) → K}, Form n f → Form m g →
    (∀ x, f (W x) * g (W x) = 0) → (∀ x, f (W x) = 0) ∨ (∀ x, g (W x) = 0)

theorem Model.domain [Finite J] (D : Model W) (r : Generated W U)
    (div : ∀ n : ℕ, 0 < n → ∀ x : G, ∃ y, n • y = x) : Domain W := by
  intro n m f g u v h
  have t := (ClosedSet.irreducible U div).2.2 _ _ (D.stable r u) (D.stable r v)
    (fun x _ => mul_eq_zero.mp (h x))
  exact t.imp (fun a x => a (Set.mem_univ x)) (fun a x => a (Set.mem_univ x))

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.domain
