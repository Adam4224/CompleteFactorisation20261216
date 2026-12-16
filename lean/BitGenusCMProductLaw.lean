module

public import BitGenusCMProductForms

@[expose] public section

/-! Keeping the same degree bound on simultaneous coordinates under addition. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}
variable {G H M : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup M]

namespace Maps

theorem const (U : X → I → K) (v : J → K) : Maps U (fun _ => v) 0 :=
  fun _ => ⟨fun _ => 1,one_ne_zero,fun _ => Rep.const _ _⟩

theorem both (u : Maps U V d) (v : Maps U W e) : Maps U (tensor V W) (d+e) := by
  intro x
  obtain ⟨a,h,t⟩ := u x
  obtain ⟨b,g,k⟩ := v x
  refine ⟨fun y => a y*b y,mul_ne_zero h g,fun i => ?_⟩
  simpa only [tensor,mul_mul_mul_comm (a _) (b _)] using (t i.1).mul (k i.2)

theorem prod {L' : Type} {Z : X → L' → K} (u : Maps U V d) (v : Maps W Z d) :
    Maps (tensor U W) (tensor V Z) d := by
  intro x
  obtain ⟨a,h,t⟩ := u x
  obtain ⟨b,g,k⟩ := v x
  refine ⟨fun y => a y*b y,mul_ne_zero h g,fun i => ?_⟩
  simpa only [tensor,mul_mul_mul_comm (a _) (b _)] using (t i.1).tensor (k i.2)

theorem left (U : X → I → K) (v : ∀ x, V x ≠ 0) : Maps (tensor U V) U 1 := by
  intro x
  obtain ⟨j,h⟩ := Function.ne_iff.mp (v x)
  refine ⟨fun y => V y j,h,fun i => ?_⟩
  simp only [mul_comm (V _ j)]
  exact Rep.coord (tensor U V) (i,j)

theorem right (u : ∀ x, U x ≠ 0) (V : X → J → K) : Maps (tensor U V) V 1 := by
  intro x
  obtain ⟨i,h⟩ := Function.ne_iff.mp (u x)
  exact ⟨fun y => U y i,h,fun j => Rep.coord (tensor U V) (i,j)⟩
end Maps

structure Law (A : G → I → K) : Prop where
  ne : ∀ x, A x ≠ 0
  plus : ∀ {X : Type} (f g : X → G),
    Maps (tensor (fun x => A (f x)) (fun x => A (g x))) (fun x => A (f x + g x)) 2

namespace Law
variable {A : G → I → K} {B : G → J → K}

theorem product (a : Law A) (b : Law B) : Law (tensor A B) := by
  refine ⟨fun x => tensor_ne (a.ne x) (b.ne x),?_⟩
  intro X f g
  let U := tensor (fun x => tensor A B (f x)) (fun x => tensor A B (g x))
  have flip : Maps U (tensor (tensor (fun x => A (f x)) (fun x => A (g x)))
      (tensor (fun x => B (f x)) (fun x => B (g x)))) 1 := by
    intro x
    refine ⟨fun _ => 1,one_ne_zero,fun i => ?_⟩
    simpa only [U,tensor,one_mul,mul_mul_mul_comm (A (f _) _) (B (f _) _)]
      using Rep.coord U ((i.1.1,i.2.1),(i.1.2,i.2.2))
  exact flip.trans ((a.plus f g).prod (b.plus f g))

theorem comp (a : Law A) (f : H →+ G) : Law (fun x => A (f x)) := by
  refine ⟨fun x => a.ne _,?_⟩
  intro X u v
  simp only [map_add]; exact a.plus (fun x => f (u x)) (fun x => f (v x))

/-- The source and target can use different coordinate sets. -/
theorem add (a : Law A) {U : X → J → K} {f g : X → G}
    (u : Maps U (fun x => A (f x)) d) (v : Maps U (fun x => A (g x)) e) :
    Maps U (fun x => A (f x + g x)) ((d+e)*2) := (u.both v).trans (a.plus f g)

theorem shift (a : Law A) (z : G) : Maps A (fun x => A (x+z)) 2 :=
  a.add (f := id) (g := fun _ => z) (.same A) (.const A (A z))
end Law
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Law.product
