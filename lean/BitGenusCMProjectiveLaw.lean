module

public import BitGenusCMProjectivePoint

@[expose] public section

/-! Extending a joint addition law from a parametrizing group to its projective closure. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


structure Model (W : G → I → K) where
  ne : ∀ x, W x ≠ 0
  col : I → (I → K) → (I → K) → I → K
  poly : ∀ {A B : (I → K) → I → K}, Map A → Map B → ∀ j, Map (fun t => col j (A t) (B t))
  law : ∀ (j : I) (a b : K) (x y : G), ∃ c : K, col j (a • W x) (b • W y) = c • W (x+y)
  scale : ∀ (j : I) (a b : K) (X Y : I → K), col j (a • X) (b • Y) = (a^2*b^2) • col j X Y
  complete : ∀ X Y : Point W, ∃ j, col j X.val Y.val ≠ 0
  rev : (I → K) → I → K
  polyRev : Map rev
  flip : ∀ (a : K) (x : G), rev (a • W x) = a • W (-x)
  rev_ne : ∀ X : Point W, rev X.val ≠ 0

namespace Model
variable {W : G → I → K} (D : Model W) {X Y Z : I → K}

theorem closure (hx : Cone W X) (hy : Cone W Y) (j : I) : Cone W (D.col j X Y) := by
  refine hx.map (D.poly Map.id (Map.const Y) j) (fun a x => ?_)
  refine hy.map (D.poly (Map.const _) Map.id j) (fun b y => ?_)
  obtain ⟨c,e⟩ := D.law j a b x y
  rw [e]
  exact (Cone.coord _ _).smul c

theorem comm (hx : Cone W X) (hy : Cone W Y) (i j : I) :
    Cross (D.col i X Y) (D.col j Y X) := by
  refine hx.cross (D.poly Map.id (Map.const Y) i) (D.poly (Map.const Y) Map.id j) (fun a x => ?_)
  refine hy.cross (D.poly (Map.const _) Map.id i) (D.poly Map.id (Map.const _) j) (fun b y => ?_)
  obtain ⟨c,e⟩ := D.law i a b x y
  obtain ⟨d,f⟩ := D.law j b a y x
  rw [e,f,add_comm y]
  exact Cross.scalar _ _ _

theorem assoc (hx : Cone W X) (hy : Cone W Y) (hz : Cone W Z) (i j k l : I) :
    Cross (D.col j (D.col i X Y) Z) (D.col l X (D.col k Y Z)) := by
  refine hx.cross (D.poly (D.poly Map.id (Map.const Y) i) (Map.const Z) j)
    (D.poly Map.id (Map.const _) l) (fun a x => ?_)
  refine hy.cross (D.poly (D.poly (Map.const _) Map.id i) (Map.const Z) j)
    (D.poly (Map.const _) (D.poly Map.id (Map.const Z) k) l) (fun b y => ?_)
  refine hz.cross (D.poly (Map.const _) Map.id j)
    (D.poly (Map.const _) (D.poly (Map.const _) Map.id k) l) (fun c z => ?_)
  obtain ⟨u,hu⟩ := D.law i a b x y
  obtain ⟨v,hv⟩ := D.law k b c y z
  rw [hu,hv]
  obtain ⟨s,hs⟩ := D.law j u c (x+y) z
  obtain ⟨t,ht⟩ := D.law l a v x (y+z)
  rw [hs,ht,add_assoc]
  exact Cross.scalar _ _ _

theorem identity (hx : Cone W X) (j : I) : Cross (D.col j (W 0) X) X := by
  refine hx.cross (D.poly (Map.const _) Map.id j) Map.id (fun a x => ?_)
  obtain ⟨c,e⟩ := D.law j 1 a 0 x
  rw [one_smul,zero_add] at e
  rw [e]
  exact Cross.scalar _ _ _

theorem inverse (hx : Cone W X) (j : I) : Cross (D.col j (D.rev X) X) (W 0) := by
  refine hx.cross (D.poly D.polyRev Map.id j) (Map.const _) (fun a x => ?_)
  obtain ⟨c,e⟩ := D.law j a a (-x) x
  rw [D.flip,e,neg_add_cancel]
  simpa using Cross.scalar c 1 (W 0)
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.assoc
