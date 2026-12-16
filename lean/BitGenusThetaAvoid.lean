module

public import BitGenusThetaTypical

@[expose] public section

/-! Avoid double points and any specified finite set of summands. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)

def Hit (g : G) (x : T.S) := ∃ y : T.S, T.sum (x,y) = g
def Free (g : G) := g ≠ 0 ∧ ∀ x : T.S, T.sum (x,x) ≠ g
def Apart (g h : G) := ∀ x : T.S, T.Hit g x → ¬T.Hit h x

theorem hit_left (x y : T.S) : T.Hit (T.sum (x,y)) x := ⟨y,rfl⟩

theorem hit_right (x y : T.S) : T.Hit (T.sum (x,y)) y :=
  ⟨x,T.abel.symm (x,y)⟩

theorem hit_cases {x y z : T.S} (ne : T.sum (x,y) ≠ 0) (h : T.Hit (T.sum (x,y)) z) :
    z = x ∨ z = y := by
  obtain ⟨w,e⟩ := h
  exact (T.unique _ _ ne e).imp (congrArg Prod.fst) (congrArg Prod.fst)

theorem apart_symm {g h : G} (a : T.Apart g h) : T.Apart h g := fun x hx hg => a x hg hx

theorem free_pair {x y : T.S} (n : y ≠ x) (m : y ≠ T.flip x) : T.Free (T.sum (x,y)) := by
  have ne := mt (T.canonical (x,y)).mp m
  refine ⟨ne,fun z e => ?_⟩
  rcases T.unique _ _ ne e with h|h <;> simp only [Prod.mk.injEq,Prod.swap_prod_mk] at h <;> grind

namespace Sample
variable {T} (U : T.Sample)

def act := T.perm U.stable

theorem act_fixed (x) : U.act x = x ↔ x ∈ U.pts :=
  Subtype.ext_iff.trans (U.fixed x).symm

theorem summands {x y : T.S} (h : U.σ (T.sum (x,y)) = T.sum (x,y))
    (hx : x ∈ U.pts) : y ∈ U.pts := by
  rw [sum,map_sub,map_add,(U.fixed _).mp hx,T.center_fixed U.stable,sub_left_inj,
    add_right_inj] at h
  exact (U.fixed _).mpr h

theorem swap {x y : T.S} (n : T.sum (x,y) ≠ 0)
    (h : U.σ (T.sum (x,y)) = T.sum (x,y)) (hx : x ∉ U.pts) : U.act x = y := by
  have e : T.sum (U.act x,U.act y) = T.sum (x,y) := (T.acts U.stable (x,y)).trans h
  rcases T.unique _ _ n e with t|t
  · exact (hx ((U.act_fixed _).mp (congrArg Prod.fst t))).elim
  exact congrArg Prod.fst t

end Sample

theorem typical_free : T.Typical T.Free := by
  refine ⟨∅,1,fun U _ => ⟨insert 0 (U.pts.image (fun x => T.sum (x,x))),?_,?_⟩⟩
  · rw [one_mul]
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)
  intro z f h
  have n : z ≠ 0 := fun e => h (Finset.mem_insert.mpr (.inl e))
  refine ⟨n,fun x e => ?_⟩
  subst z
  have m : x ∈ U.pts := by
    by_contra k
    exact k ((U.act_fixed _).mp (U.swap n f k))
  exact h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m))

theorem typical_miss (x : T.S) : T.Typical (fun z => ¬T.Hit z x) := by
  refine ⟨{x.val},1,fun U f => ⟨U.pts.image (fun y => T.sum (x,y)),?_,?_⟩⟩
  · rw [one_mul]
    exact Finset.card_image_le.trans (Nat.le_succ _)
  rintro z fz nz ⟨y,rfl⟩
  exact nz (Finset.mem_image_of_mem _ (U.summands fz ((U.fixed x).mpr (f _ (by simp)))))

theorem typical_apart {g : G} (ng : g ≠ 0) : T.Typical (fun z => T.Apart g z) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := T.onto g
  apply ((T.typical_miss x).both (T.typical_miss y)).mono
  rintro z ⟨a,b⟩ w h
  rcases T.hit_cases ng h with rfl|rfl
  · exact a
  exact b

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.typical_apart
