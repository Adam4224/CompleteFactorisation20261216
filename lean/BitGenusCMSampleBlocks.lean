module

public import BitGenusCMSampleSquare

@[expose] public section

/-! Amplify an interpolation bound using entire blocks cut out by forms. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}

theorem Rep.product (s : Finset Y) {f : Y → X → K} (h : ∀ i ∈ s, Rep U d (f i)) :
    Rep U (s.card*d) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,zero_mul,Finset.prod_empty];exact Rep.const _ _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Capacity.indexed (h : Capacity U d n) (t : Finset Y) (x : Y → X)
    (u : ∀ i ∈ t, ∃ f, Rep U d f ∧ f (x i) ≠ 0 ∧ ∀ j ∈ t, f (x j) ≠ 0 → j = i) :
    t.card ≤ n := by
  have inj : Set.InjOn x t := by
    intro i hi j hj eq
    obtain ⟨_,_,nz,z⟩ := u j hj
    exact z i hi (eq.symm ▸ nz)
  rw [← Finset.card_image_of_injOn inj]
  apply h
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨f,r,nz,z⟩ := u i hi
  refine ⟨f,r,nz,fun q hq => ?_⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
  exact fun a => congrArg x (z _ hj a)

theorem Capacity.blocks (t : Finset Y) (s : Finset Z) (x : Y → Z → X)
    (h : Capacity U (d+t.card*e) n)
    (each : ∀ i ∈ t, Interp (fun j => U (x i j)) d s)
    (block : ∀ i ∈ t, ∀ j ∈ s, ∀ k ∈ t, ∃ f, Rep U e f ∧ f (x i j) ≠ 0 ∧
      (i ≠ k → ∀ l ∈ s, f (x k l) = 0)) : t.card*s.card ≤ n := by
  rw [← Finset.card_product]
  refine h.indexed _ (fun p => x p.1 p.2) ?_
  rintro ⟨i,j⟩ a
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp a
  obtain ⟨f,⟨P,r,eq⟩,v,z⟩ := each i hi j hj
  choose! b g nz kill using block i hi j hj
  have p : Rep U d (fun y => P (U y)) := ⟨_,r,fun _ => rfl⟩
  refine ⟨_,p.mul (Rep.product t g),mul_ne_zero (by rwa [← eq])
    (Finset.prod_ne_zero_iff.mpr nz),?_⟩
  rintro ⟨k,l⟩ a b'
  obtain ⟨hk,hl⟩ := Finset.mem_product.mp a
  have e : i = k := by
    by_contra ne
    exact right_ne_zero_of_mul b' (Finset.prod_eq_zero hk (kill k hk ne l hl))
  subst k
  exact Prod.ext rfl (z _ hl (by rw [eq];exact left_ne_zero_of_mul b'))

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Capacity.blocks
