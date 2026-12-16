module

public import CantorPointCountBase
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! Astra 6.2. Quadratic extension operations for the point-count
description of the actual quintic sampler. -/
noncomputable section
namespace CantorPointCountField
open Polynomial CantorPointCountBase
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

abbrev Base (p : ℕ) := ZMod p
abbrev Ext (p : ℕ) [Fact p.Prime] := GaloisField p 2

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def lift (p : ℕ) [Fact p.Prime] : Base p →+* Ext p := algebraMap (Base p) (Ext p)

def conjugate (p : ℕ) [Fact p.Prime] : Ext p →+* Ext p := frobenius (Ext p) p

theorem lift_injective : Function.Injective (lift p) := (lift p).injective

theorem conjugate_lift (x : Base p) : conjugate p (lift p x) = lift p x := by
  change (lift p x)^p = lift p x
  rw [←map_pow,ZMod.pow_card]

theorem conjugate_twice (x : Ext p) : conjugate p (conjugate p x) = x := by
  letI : Fintype (Ext p) := Fintype.ofFinite _
  change (x^p)^p = x
  rw [←pow_mul,←pow_two,←GaloisField.card p 2 (by decide),Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

theorem conjugate_comp_lift : (conjugate p).comp (lift p) = lift p :=
  RingHom.ext conjugate_lift

theorem eval_lift (f : (Base p)[X]) (r : Base p) :
    (f.map (lift p)).eval (lift p r) = lift p (f.eval r) := by
  rw [eval_map,eval₂_at_apply]

theorem eval_conjugate (f : (Base p)[X]) (x : Ext p) :
    (f.map (lift p)).eval (conjugate p x) = conjugate p ((f.map (lift p)).eval x) := by
  calc
    _ = f.eval₂ (lift p) (conjugate p x) := eval_map _ _
    _ = f.eval₂ ((conjugate p).comp (lift p)) (conjugate p x) := by rw [conjugate_comp_lift]
    _ = _ := by rw [←eval₂_map,eval₂_at_apply]

theorem fixed_iff_base (x : Ext p) :
    conjugate p x = x ↔ ∃ r : Base p,lift p r = x := by
  have pos : 1 < p := (Fact.out : p.Prime).one_lt
  let poly : (Ext p)[X] := X^p-X
  have pn : poly ≠ 0 := Polynomial.X_pow_sub_X_ne_zero pos
  have deg : poly.natDegree = p := Polynomial.natDegree_X_pow_sub_X pos
  let embedded := (Finset.univ : Finset (Base p)).image (lift p)
  have cd : embedded.card = p := by
    simp [embedded,Finset.card_image_of_injective _ lift_injective,ZMod.card]
  have sub : embedded ⊆ poly.roots.toFinset := by
    intro y hy
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hy
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots pn).mpr
    have t : (lift p r)^p = lift p r := conjugate_lift r
    simp [IsRoot,poly,t]
  have eq : embedded = poly.roots.toFinset :=
    Finset.eq_of_subset_of_card_le sub (by
      rw [cd]
      exact ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans_eq deg)
  constructor
  · intro fixed
    have t : x^p = x := fixed
    have r : poly.IsRoot x := by simp [IsRoot,poly,t]
    have em : x ∈ embedded := eq.symm ▸ (Multiset.mem_toFinset.mpr ((mem_roots pn).mpr r))
    obtain ⟨b,_,e⟩ := Finset.mem_image.mp em
    exact ⟨b,e⟩
  · rintro ⟨r,rfl⟩
    exact conjugate_lift r

theorem map_monic_dvd {u f : (Base p)[X]} (hm : u.Monic)
    (div : u.map (lift p) ∣ f.map (lift p)) : u ∣ f := by
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  apply Polynomial.map_injective _ lift_injective
  rw [map_modByMonic _ hm,Polynomial.map_zero]
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).mpr div

theorem quadratic_has_root {u : (Base p)[X]} (mon : u.Monic) (degree : u.natDegree = 2) :
    ∃ r : Ext p,(u.map (lift p)).eval r = 0 := by
  by_cases b : ∃ x : Base p,u.eval x = 0
  · obtain ⟨x,h⟩ := b
    exact ⟨lift p x,by simp [eval_lift,h]⟩
  have ir : Irreducible u := by
    apply (mon.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [degree]) (by rw [degree]; decide)).mpr
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro x hx
    exact b ⟨x,(mem_roots mon.ne_zero).mp hx⟩
  letI : Fact (Irreducible u) := ⟨ir⟩
  let basis := (AdjoinRoot.powerBasis mon.ne_zero).basis
  letI : Fintype (AdjoinRoot u) := Fintype.ofEquiv _ basis.equivFun.toEquiv.symm
  have card : Fintype.card (AdjoinRoot u) = p^2 := by
    rw [Module.card_fintype basis, ZMod.card, Fintype.card_fin, AdjoinRoot.powerBasis_dim, degree]
  let alg := GaloisField.algEquivGaloisFieldOfFintype p 2 card
  refine ⟨alg (AdjoinRoot.root u),?_⟩
  rw [eval_map]
  change aeval (alg (AdjoinRoot.root u)) u = 0
  rw [aeval_algHom_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero]

theorem lift_has_square_root (a : Base p) : ∃ x : Ext p,x^2 = lift p a := by
  let u : (Base p)[X] := X^2-C a
  have mon : u.Monic := by
    rw [show u = X^2+C (-a) from by simp [u,sub_eq_add_neg]]
    exact monic_X_pow_add_C _ two_ne_zero
  have dg : u.natDegree = 2 := natDegree_X_pow_sub_C a
  obtain ⟨x,h⟩ := quadratic_has_root mon dg
  exact ⟨x,by simpa [u,sub_eq_zero] using h⟩


end CantorPointCountField
