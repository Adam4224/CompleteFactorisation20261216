module

public import BitGenusThetaBranchOrder

@[expose] public section

/-! Over a sufficiently large finite extension, sets of size bounded
linearly in the number of curve points can be avoided simultaneously. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)

structure Sample where
  σ : G ≃+ G
  stable : T.Stable σ
  pts : Finset T.S
  fixed : ∀ x : T.S, x ∈ pts ↔ σ x.val = x.val

def Rich := ∀ (L : Finset G) (n : ℕ), ∃ U : T.Sample,
  (∀ x ∈ L, U.σ x = x) ∧ n < U.pts.card

def Typical (P : G → Prop) := ∃ (L : Finset G) (c : ℕ), ∀ U : T.Sample,
  (∀ x ∈ L, U.σ x = x) → ∃ B : Finset G, B.card ≤ c*(U.pts.card+1) ∧
    ∀ z, U.σ z = z → z ∉ B → P z

namespace Typical
variable {T} {P Q : G → Prop}

theorem mono (h : T.Typical P) (e : ∀ z, P z → Q z) : T.Typical Q := by
  obtain ⟨L,c,h⟩ := h
  refine ⟨L,c,fun U f => ?_⟩
  obtain ⟨B,n,hB⟩ := h U f
  exact ⟨B,n,fun z a b => e z (hB z a b)⟩

theorem both (h : T.Typical P) (k : T.Typical Q) : T.Typical (fun z => P z ∧ Q z) := by
  obtain ⟨L,c,h⟩ := h
  obtain ⟨M,d,k⟩ := k
  refine ⟨L ∪ M,c+d,fun U f => ?_⟩
  obtain ⟨B,n,hB⟩ := h U (fun x hx => f x (Finset.mem_union_left _ hx))
  obtain ⟨A,m,hA⟩ := k U (fun x hx => f x (Finset.mem_union_right _ hx))
  rw [add_mul]
  exact ⟨B ∪ A,(Finset.card_union_le _ _).trans (Nat.add_le_add n m),fun z a b =>
    ⟨hB z a (fun v => b (Finset.mem_union_left _ v)),hA z a (fun v => b (Finset.mem_union_right _ v))⟩⟩

theorem shift (h : T.Typical P) (a : G) : T.Typical (fun z => P (a+z)) := by
  obtain ⟨L,c,h⟩ := h
  refine ⟨insert a L,c,fun U f => ?_⟩
  obtain ⟨B,n,hB⟩ := h U (fun x hx => f x (Finset.mem_insert_of_mem hx))
  refine ⟨B.image (· - a),Finset.card_image_le.trans n,fun z hz nz => hB _ ?_ ?_⟩
  · rw [map_add,f a (Finset.mem_insert_self ..),hz]
  intro t
  exact nz (Finset.mem_image.mpr ⟨_,t,add_sub_cancel_left a z⟩)

theorem negate (h : T.Typical P) : T.Typical (fun z => P (-z)) := by
  obtain ⟨L,c,h⟩ := h
  refine ⟨L,c,fun U f => ?_⟩
  obtain ⟨B,n,hB⟩ := h U f
  refine ⟨B.image Neg.neg,Finset.card_image_le.trans n,fun z hz nz => hB _
    (by rw [map_neg,hz]) ?_⟩
  intro t
  exact nz (Finset.mem_image.mpr ⟨_,t,neg_neg z⟩)

theorem some (h : T.Typical P) (rich : T.Rich) : ∃ z, P z := by
  obtain ⟨L,c,h⟩ := h
  obtain ⟨U,f,m⟩ := rich L (4*c+3)
  obtain ⟨B,n,hB⟩ := h U f
  by_contra! no
  let A := U.pts
  let pairs := (A ×ˢ A).filter (fun z => z.2 ≠ T.flip z.1)
  have sub : pairs ⊆ B.biUnion (fun t =>
      let z := (T.onto t).choose
      ({z,z.swap} : Finset (T.S × T.S))) := by
    intro z hz
    obtain ⟨p,q⟩ := Finset.mem_filter.mp hz
    obtain ⟨i,j⟩ := Finset.mem_product.mp p
    have fs : U.σ (T.sum z) = T.sum z := by
      rw [sum,map_sub,map_add,(U.fixed _).mp i,(U.fixed _).mp j,T.center_fixed U.stable]
    have mem : T.sum z ∈ B := Classical.byContradiction fun e => no _ (hB _ fs e)
    refine Finset.mem_biUnion.mpr ⟨_,mem,?_⟩
    have t := T.unique z _ (mt (T.canonical z).mp q) (T.onto (T.sum z)).choose_spec
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact t.imp Eq.symm (fun e => by rw [e,Prod.swap_swap])
  have small : pairs.card ≤ B.card * 2 := by
    apply (Finset.card_le_card sub).trans
    apply Finset.card_biUnion_le_card_mul
    exact fun _ _ => Finset.card_le_two
  have cover : A ×ˢ A ⊆ pairs ∪ A.image (fun x => (x,T.flip x)) := by
    rintro ⟨x,y⟩ h
    by_cases e : y = T.flip x
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,(Finset.mem_product.mp h).1,Prod.ext rfl e.symm⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,e⟩)
  have big := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add small Finset.card_image_le))
  rw [Finset.card_product] at big
  unfold A at big
  nlinarith

end Typical
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.Typical.some
