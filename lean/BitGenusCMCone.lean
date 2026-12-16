module

public import BitGenusCMBasepoint

@[expose] public section

/-! The affine cone over the projective closure of a family of points. Polynomial identities extend in each argument. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]


inductive Poly : ((I → K) → K) → Prop
  | const (a : K) : Poly (fun _ => a)
  | coord (i : I) : Poly (fun x => x i)
  | add {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x * g x)

def Map (A : (I → K) → I → K) := ∀ i, Poly (fun x => A x i)

theorem Poly.pow {f : (I → K) → K} (h : Poly f) (n : ℕ) : Poly (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem Poly.sum {J : Type} [Fintype J] {F : J → (I → K) → K} (h : ∀ i, Poly (F i)) :
    Poly (fun x => ∑ i, F i x) := by
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Poly.comp {f : (I → K) → K} (h : Poly f) {A} (a : Map A) :
    Poly (fun x => f (A x)) := by
  induction h with
  | const c => exact .const _
  | coord i => exact a i
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

theorem Map.id : Map (fun x : I → K => x) := fun i => Poly.coord i
theorem Map.const (a : I → K) : Map (fun _ => a) := fun _ => Poly.const _
theorem Map.comp {A B : (I → K) → I → K} (a : Map A) (b : Map B) :
    Map (fun x => A (B x)) := fun i => (a i).comp b

def Cone (W : G → I → K) (X : I → K) :=
  ∀ f g, Poly f → Poly g → (∀ (a : K) (x : G), f (a • W x) = g (a • W x)) → f X = g X

variable {W : G → I → K} {X Y Z : I → K}
theorem Cone.coord (W : G → I → K) (x : G) : Cone W (W x) :=
  fun _ _ _ _ h => by simpa using h 1 x

theorem Cone.smul (h : Cone W X) (a : K) : Cone W (a • X) := by
  have p : Map (fun x : I → K => a • x) := fun i => (Poly.const a).mul (Poly.coord i)
  intro f g hf hg e
  exact h _ _ (hf.comp p) (hg.comp p) fun b y => by rw [smul_smul]; exact e _ _

theorem Cone.map (h : Cone W X) {A : (I → K) → I → K} (a : Map A)
    (e : ∀ (b : K) (x : G), Cone W (A (b • W x))) : Cone W (A X) :=
  fun f g hf hg d => h _ _ (hf.comp a) (hg.comp a) fun b y => e b y f g hf hg d

def Cross (X Y : I → K) := ∀ i j, X i * Y j = X j * Y i

theorem Cross.scalar (a b : K) (X : I → K) : Cross (a • X) (b • X) := by
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem Cone.cross (h : Cone W X) {A B : (I → K) → I → K} (a : Map A) (b : Map B)
    (e : ∀ (c : K) (x : G), Cross (A (c • W x)) (B (c • W x))) : Cross (A X) (B X) :=
  fun i j => h _ _ ((a i).mul (b j)) ((a j).mul (b i)) fun c x => e c x i j

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Cone.cross
