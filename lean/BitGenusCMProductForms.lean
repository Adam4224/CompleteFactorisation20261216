module

public import BitGenusCMLocalSamples

@[expose] public section

/-! Common homogeneous degrees for two projective coordinate systems. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}

def tensor (U : X → I → K) (V : X → J → K) (x : X) (i : I × J) := U x i.1 * V x i.2

theorem tensor_ne {x : X} (u : U x ≠ 0) (v : V x ≠ 0) : tensor U V x ≠ 0 := by
  obtain ⟨i,a⟩ := Function.ne_iff.mp u
  obtain ⟨j,b⟩ := Function.ne_iff.mp v
  exact fun h => (mul_ne_zero a b) (congrFun h (i,j))

theorem Form.decompose {F : (I → K) → K} (h : Form (n+1) F)
    (P : ((I → K) → K) → Prop) (zero : P (fun _ => 0))
    (add : ∀ f g, P f → P g → P (fun X => f X + g X))
    (step : ∀ f, Form n f → ∀ i, P (fun X => f X * X i)) : P F := by
  generalize he : n+1 = k at h
  induction h with
  | zero => exact zero
  | const => omega
  | add _ _ a b => exact add _ _ (a he) (b he)
  | step i h _ => cases he;exact step _ h i

theorem Form.constant_value {F : (I → K) → K} (h : Form 0 F) (x y) : F x = F y := by
  simpa using (h.scale 0 x).symm.trans (by simpa using h.scale 0 y)

theorem Form.tensor {F : (I → K) → K} {H : (J → K) → K} (h : Form d F)
    (g : Form d H) (U : X → I → K) (V : X → J → K) :
    Rep (Projective.tensor U V) d (fun x => F (U x) * H (V x)) := by
  induction h generalizing H with
  | zero n => simp only [zero_mul]; exact Rep.zero _ _
  | const a =>
    exact ⟨_,Form.const (a * H 0),fun x => congrArg (a * ·) (g.constant_value _ _)⟩
  | add _ _ a b => simp only [add_mul]; exact (a g).add (b g)
  | @step n F i h ih =>
    refine g.decompose (fun H => Rep (Projective.tensor U V) (n+1)
      (fun x => F (U x) * U x i * H (V x))) ?_ ?_ ?_
    · simp only [mul_zero];exact Rep.zero _ _
    · intro f g a b; simp only [mul_add];exact a.add b
    intro f hf j
    have a := (ih hf).mul (Rep.coord (Projective.tensor U V) (i,j))
    simpa only [Projective.tensor,mul_mul_mul_comm (F _) (f _) (U _ i) (V _ j)] using a

theorem Rep.tensor {f g : X → K} (u : Rep U d f) (v : Rep V d g) :
    Rep (Projective.tensor U V) d (fun x => f x * g x) := by
  obtain ⟨_,a,e⟩ := u
  obtain ⟨_,b,t⟩ := v
  rw [funext e,funext t]
  exact a.tensor b U V

theorem Rep.pre {f : X → K} (u : Rep U d f) (x : Y → X) :
    Rep (fun y => U (x y)) d (fun y => f (x y)) := by
  obtain ⟨_,a,e⟩ := u
  exact ⟨_,a,fun y => e (x y)⟩

def Maps (U : X → I → K) (V : X → J → K) (d : ℕ) :=
  ∀ x, ∃ c : X → K, c x ≠ 0 ∧ ∀ j, Rep U d (fun y => c y * V y j)

namespace Maps
theorem same (U : X → I → K) : Maps U U 1 := by
  intro x
  exact ⟨fun _ => 1,one_ne_zero,fun i => (Rep.coord U i).scalar 1⟩

theorem pre (u : Maps U V d) (x : Y → X) : Maps (fun y => U (x y)) (fun y => V (x y)) d := by
  intro y
  obtain ⟨c,h,t⟩ := u (x y)
  exact ⟨fun z => c (x z),h,fun i => (t i).pre x⟩

theorem pull {f c : X → K} (h : ∀ i, Rep U d (fun x => c x * V x i))
    (r : Rep V e f) : Rep U (d*e) (fun x => c x ^ e * f x) := by
  obtain ⟨P,t,z⟩ := r
  rw [funext z]
  clear z
  induction t with
  | zero => simp only [mul_zero]; exact Rep.zero _ _
  | const => simp only [pow_zero,one_mul,Nat.mul_zero];exact Rep.const _ _
  | add _ _ a b => simp only [mul_add];exact a.add b
  | step i _ a =>
    rw [Nat.mul_succ]
    simpa only [pow_succ,mul_mul_mul_comm (c _ ^ _) (c _)] using a.mul (h i)

theorem trans (u : Maps U V d) (v : Maps V W e) : Maps U W (d*e) := by
  intro x
  obtain ⟨c,a,h⟩ := u x
  obtain ⟨b,t,g⟩ := v x
  refine ⟨fun y => c y^e*b y,mul_ne_zero (pow_ne_zero _ a) t,fun j => ?_⟩
  simp only [mul_assoc];exact pull h (g j)

theorem pad (u : Maps U V d) (nz : ∀ x, U x ≠ 0) (le : d ≤ e) : Maps U V e := by
  intro x
  obtain ⟨c,a,h⟩ := u x
  obtain ⟨i,b⟩ := Function.ne_iff.mp (nz x)
  refine ⟨fun y => c y * U y i ^ (e-d),mul_ne_zero a (pow_ne_zero _ b),fun j => ?_⟩
  simpa only [one_mul,Nat.add_sub_of_le le,mul_right_comm (c _) (V _ j)]
    using (h j).mul ((Rep.coord U i).pow (e-d))

theorem samples [Infinite K] (u : Maps U V d) (s : Finset X) :
    ∃ c : X → K, (∀ j, Rep U d (fun y => c y * V y j)) ∧ ∀ y ∈ s, c y ≠ 0 := by
  refine Rect.simultaneous (fun c => ∀ j, Rep U d (fun y => c y * V y j))
    (fun j => by simp only [Pi.zero_apply,zero_mul];exact Rep.zero _ _) ?_ s ?_
  · intro c b h g a j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
    exact (h j).add ((g j).scalar a)
  intro x _
  obtain ⟨c,a,h⟩ := u x
  exact ⟨c,h,a⟩
end Maps
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Maps.samples
