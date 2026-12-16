module

public import BitGenusAbelCount

@[expose] public section

/-! A theta divisor on a surface, at the level of geometric points.
The two intersection points are listed with multiplicities. At a fixed
point of the symmetry exchanging the two translates, their tangent lines
agree and the intersection is counted twice. -/
noncomputable section
namespace BitGenusTheta
open BitGenusAbelCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {G : Type} [AddCommGroup G]

structure Theta (G : Type) [AddCommGroup G] where
  S : Set G
  infinite : S.Infinite
  c : G
  symmetry : ∀ x, c - x ∈ S ↔ x ∈ S
  intersection : ∀ a : G, a ≠ 0 → ∃ P Q : G,
    (∀ x, x ∈ S ∧ x - a ∈ S ↔ x = P ∨ x = Q) ∧
    (∀ x ∈ S, x + x = c + a → P = Q)

namespace Theta
variable (T : Theta G)

def translate (t : G) : Theta G where
  S := {x | x - t ∈ T.S}
  infinite := by
    intro h
    apply T.infinite
    exact (h.image (fun x => x - t)).subset (by
      intro x hx
      exact ⟨x+t,by simpa,add_sub_cancel_right _ _⟩)
  c := T.c + (t+t)
  symmetry x := by
    change T.c + (t+t) - x - t ∈ T.S ↔ x - t ∈ T.S
    rw [show T.c + (t+t) - x - t = T.c - (x - t) by abel,T.symmetry]
  intersection := by
    intro a ha
    obtain ⟨P,Q,both,dbl⟩ := T.intersection a ha
    refine ⟨P+t,Q+t,fun x => ?_,fun x hx he => ?_⟩
    · change x - t ∈ T.S ∧ x - a - t ∈ T.S ↔ _
      rw [sub_right_comm x a t, both, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    · exact congrArg (· + t) (dbl (x-t) hx (by
        calc
          _ = x+x - (t+t) := by abel
          _ = _ := by rw [he]; abel))

theorem no_period (a : G) (h : ∀ x ∈ T.S, x - a ∈ T.S) : a = 0 := by
  by_contra ne
  obtain ⟨P,Q,both,_⟩ := T.intersection a ne
  apply T.infinite
  exact ((Set.finite_singleton Q).insert P).subset (fun x hx =>
    (both x).mp ⟨hx,h x hx⟩)

theorem center_unique (b : G) (h : ∀ x ∈ T.S, b - x ∈ T.S) : b = T.c := by
  apply sub_eq_zero.mp
  apply T.no_period
  intro x hx
  rw [show x - (b - T.c) = T.c - (b - x) by abel,T.symmetry]
  exact h x hx

def Stable (f : G ≃+ G) := ∀ x, f x ∈ T.S ↔ x ∈ T.S

theorem center_fixed {f : G ≃+ G} (h : T.Stable f) : f T.c = T.c := by
  apply T.center_unique
  intro x hx
  obtain ⟨z,rfl⟩ := f.surjective x
  rw [← map_sub,h,T.symmetry]
  exact (h z).mp hx

def flip (x : T.S) : T.S := ⟨T.c - x.val,(T.symmetry _).mpr x.property⟩

theorem flip_flip : Function.Involutive T.flip :=
  fun x => Subtype.ext (sub_sub_cancel T.c x.val)

def sum (z : T.S × T.S) : G := z.1.val + z.2.val - T.c

theorem canonical (z : T.S × T.S) : T.sum z = 0 ↔ z.2 = T.flip z.1 := by
  rw [sum,sub_eq_zero,Subtype.ext_iff]
  change _ ↔ z.2.val = T.c - z.1.val
  rw [eq_sub_iff_add_eq,add_comm]

theorem incidence (a x : G) : x ∈ T.S ∧ x - a ∈ T.S ↔
    x ∈ T.S ∧ T.c + a - x ∈ T.S := by
  rw [show T.c + a - x = T.c - (x-a) by abel,T.symmetry]

theorem onto : Function.Surjective T.sum := by
  intro a
  by_cases ha : a = 0
  · obtain ⟨x,hx⟩ := T.infinite.nonempty
    exact ⟨(⟨x,hx⟩,T.flip ⟨x,hx⟩),ha ▸ (T.canonical _).mpr rfl⟩
  obtain ⟨P,Q,both,_⟩ := T.intersection a ha
  have hp := (T.incidence a P).mp ((both P).mpr (.inl rfl))
  refine ⟨(⟨_,hp.1⟩,⟨_,hp.2⟩),?_⟩
  change P + (T.c + a - P) - T.c = a
  abel

theorem unique (x z : T.S × T.S) (ne : T.sum x ≠ 0) (eq : T.sum z = T.sum x) :
    z = x ∨ z = x.swap := by
  let a := T.sum x
  obtain ⟨P,Q,both,dbl⟩ := T.intersection a ne
  have mem (u v : T.S) (e : u.val + v.val - T.c = a) : u.val = P ∨ u.val = Q := by
    apply (both _).mp
    rw [T.incidence,← e,show T.c + (u.val + v.val - T.c) - u.val = v.val by abel]
    exact ⟨u.property,v.property⟩
  have z1 := mem z.1 z.2 eq
  have x1 := mem x.1 x.2 rfl
  have x2 := mem x.2 x.1 (by rw [add_comm]; rfl)
  have h : z.1.val = x.1.val ∨ z.1.val = x.2.val := by
    by_cases same : x.1.val = x.2.val
    · have e := dbl _ x.1.property (by
        change _ = T.c + (x.1.val + x.2.val - T.c)
        rw [← same]; abel)
      grind
    · grind
  have hh := sub_left_inj.mp eq
  rcases h with h|h
  · left
    exact Prod.ext (Subtype.ext h) (Subtype.ext (add_left_cancel (h ▸ hh : x.1.val + z.2.val = _)))
  · right
    rw [h,add_comm x.1.val] at hh
    exact Prod.ext (Subtype.ext h) (Subtype.ext (add_left_cancel hh))

def abel : Abel T.flip G where
  origin := 0
  d := T.sum
  onto := T.onto
  symm z := by simp only [sum,Prod.fst_swap,Prod.snd_swap,add_comm]
  canonical := T.canonical
  unique := T.unique

variable {f : G ≃+ G}

theorem stable_translate {u t : G} (class_fixed : ∀ x, f x - u ∈ T.S ↔ x ∈ T.S)
    (lang : f t - t = -u) : (T.translate t).Stable f := by
  intro x
  change f x - t ∈ T.S ↔ x - t ∈ T.S
  have ht : f t + u = t := by
    rw [sub_eq_iff_eq_add.mp lang]; abel
  rw [← class_fixed (x-t),map_sub,sub_sub,ht]

def perm (h : T.Stable f) : Equiv.Perm T.S :=
  f.toEquiv.subtypeEquiv (fun x => (h x).symm)

theorem perm_iterate (h : T.Stable f) (n : ℕ) (x : T.S) :
    ((T.perm h)^[n] x).val = f^[n] x.val := by
  have e : Function.Semiconj (fun z : T.S => z.val) (T.perm h) f := fun _ => rfl
  exact e.iterate_right n x

theorem comm (h : T.Stable f) (x : T.S) : T.perm h (T.flip x) = T.flip (T.perm h x) := by
  apply Subtype.ext
  change f (T.c - x.val) = T.c - f x.val
  rw [map_sub,T.center_fixed h]

theorem acts (h : T.Stable f) (z : T.S × T.S) :
    T.sum (pairF (T.perm h) z) = f (T.sum z) := by
  change f z.1.val + f z.2.val - T.c = f (z.1.val + z.2.val - T.c)
  rw [map_sub,map_add,T.center_fixed h]

theorem twists (h : T.Stable f) (z : T.S × T.S) :
    T.sum (pairF (T.flip ∘ T.perm h) z) = -f (T.sum z) := by
  rw [← T.acts h]
  change T.c - f z.1.val + (T.c - f z.2.val) - T.c = -(f z.1.val + f z.2.val - T.c)
  abel

def curve (h : T.Stable f) (fin : ∀ n : ℕ, 0 < n → Finite {y : G // f^[n] y = y}) :
    BitGenusGeometricMark.Curve where
  Point := T.S
  F := T.perm h
  invol := T.flip
  square := T.flip_flip
  comm := T.comm h
  finite n hn := by
    let : Finite {y : G // f^[n] y = y} := fin n hn
    exact Finite.of_injective (fun x =>
      (⟨x.val.val,(T.perm_iterate h n x.val).symm.trans (congrArg Subtype.val x.property)⟩ :
        {y : G // f^[n] y = y}))
      (fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : {y : G // f^[n] y = y} => z.val) e)))

end Theta
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.abel
