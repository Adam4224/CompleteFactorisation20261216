module

public import BitGenusCMCone

@[expose] public section

/-! Projective points represented by one vector from each nonzero scalar orbit. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]


variable {W : G → I → K} {X Y Z : I → K}

theorem Cross.multiple (e : Cross X Y) (hx : X ≠ 0) : ∃ a : K, Y = a • X := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change X i ≠ 0 at hi
  refine ⟨Y i / X i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,e,mul_comm]

def orbit (X Y : I → K) := ∃ a : K, a ≠ 0 ∧ Y = a • X

theorem in_orbit (X : I → K) : ∃ Y, orbit X Y := ⟨X,1,one_ne_zero,(one_smul _ _).symm⟩

def norm (X : I → K) := (in_orbit X).choose
theorem norm_spec (X : I → K) : ∃ a : K, a ≠ 0 ∧ norm X = a • X := (in_orbit X).choose_spec

theorem norm_smul {a : K} (ha : a ≠ 0) (X : I → K) : norm (a • X) = norm X := by
  have eq : orbit (a • X) = orbit X := by
    funext Y
    apply propext
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,mul_ne_zero hb ha,(smul_smul b a X)⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b*a⁻¹,mul_ne_zero hb (inv_ne_zero ha),by rw [mul_smul,inv_smul_smul₀ ha]⟩
  exact (show Classical.choose (p := orbit (a • X)) (in_orbit _) =
    Classical.choose (p := orbit X) (in_orbit _) by congr 1)

theorem norm_norm (X : I → K) : norm (norm X) = norm X := by
  obtain ⟨a,ha,e⟩ := norm_spec X
  exact (congrArg norm e).trans (norm_smul ha X)

theorem norm_ne (h : X ≠ 0) : norm X ≠ 0 := by
  obtain ⟨a,ha,e⟩ := norm_spec X
  rw [e]
  exact smul_ne_zero ha h

theorem Cross.norm_eq (e : Cross X Y) (hx : X ≠ 0) (hy : Y ≠ 0) : norm X = norm Y := by
  obtain ⟨a,rfl⟩ := e.multiple hx
  exact (norm_smul (show a ≠ 0 by rintro rfl; simp at hy) X).symm

structure Point (W : G → I → K) where
  val : I → K
  nonzero : val ≠ 0
  cone : Cone W val
  normal : norm val = val

def point (h : Cone W X) (hx : X ≠ 0) : Point W where
  val := norm X
  nonzero := norm_ne hx
  cone := by obtain ⟨a,_,e⟩ := norm_spec X; rw [e]; exact h.smul _
  normal := norm_norm X

@[ext] theorem Point.ext {x y : Point W} (e : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem Point.eq {x y : Point W} (e : Cross x.val y.val) : x = y := by
  apply Point.ext
  rw [← x.normal,← y.normal]
  exact e.norm_eq x.nonzero y.nonzero

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Point.eq
