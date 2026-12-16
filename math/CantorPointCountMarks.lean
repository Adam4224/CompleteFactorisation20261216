module

public import CantorPointCountExtension

@[expose] public section

/-! Astra 6.2. A monic quadratic contributes two root marks over the
quadratic field, except that a double base root contributes one. -/
noncomputable section
namespace CantorPointCountMarks
open Polynomial GuardedCantorAffine CantorPointCountBase CantorPointCountSplit
open CantorPointCountField CantorPointCountExtension
open scoped Polynomial Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2700000

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem card_two_values {L : Type*} (r s : L) (P : L → Prop)
    (values : ∀ x, P x ↔ x = r ∨ x = s) :
    Nat.card {x // P x} = if r=s then 1 else 2 := by
  by_cases h : r=s
  · let e : {x // P x} ≃ Unit :=
      ⟨fun _ => (),fun _ => ⟨r,(values r).mpr (Or.inl rfl)⟩,
        fun z => Subtype.ext (((values z.1).mp z.2).elim Eq.symm (fun e => h.trans e.symm)),
        fun _ => rfl⟩
    simpa [h] using Nat.card_congr e
  · let encode (i : Bool) : {x // P x} :=
      if i then ⟨r,(values r).mpr (Or.inl rfl)⟩ else ⟨s,(values s).mpr (Or.inr rfl)⟩
    have bij : Function.Bijective encode := by
      constructor
      · rintro (_ | _) (_ | _) e <;> simp_all [encode,eq_comm]
      · intro v
        rcases (values v.1).mp v.2 with e | e
        · exact ⟨true,Subtype.ext (by simpa [encode] using e.symm)⟩
        · exact ⟨false,Subtype.ext (by simpa [encode] using e.symm)⟩
    simpa [h,Nat.card_eq_fintype_card] using (Nat.card_congr (Equiv.ofBijective encode bij)).symm

theorem indicator_sum {α : Type*} [Fintype α] (P : α → Prop) :
    (∑ z : α, if P z then 1 else 0) = Nat.card {z // P z} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]

abbrev RootFibre {f : (Base p)[X]} (z : Part f 2) :=
  {x : Ext p // (z.1.1.u.map (lift p)).eval x = 0}

private theorem repeated_base {u : (Base p)[X]} {r s : Ext p}
    (shape : u.map (lift p) = quadratic r s) :
    r=s ↔ ∃ t : Base p,u = quadratic t t := by
  constructor
  · intro e
    have hr : (u.map (lift p)).eval r = 0 := by rw [shape,eval_quadratic,sub_self,zero_mul]
    have hc : (u.map (lift p)).eval (conjugate p r) = 0 := by
      rw [eval_conjugate,hr,map_zero]
    rw [shape,←e,eval_quadratic,mul_self_eq_zero,sub_eq_zero] at hc
    obtain ⟨t,h⟩ := (fixed_iff_base r).mp hc
    refine ⟨t,Polynomial.map_injective _ lift_injective ?_⟩
    rw [shape,←e,←h]
    simp [quadratic]
  · rintro ⟨t,ht⟩
    have old : u.map (lift p) = quadratic (lift p t) (lift p t) := by rw [ht]; simp [quadratic]
    have roots (x : Ext p) (h : (u.map (lift p)).eval x = 0) : x=lift p t := by
      rwa [old,eval_quadratic,mul_self_eq_zero,sub_eq_zero] at h
    have e := roots r (by rw [shape,eval_quadratic,sub_self,zero_mul])
    have e' := roots s (by rw [shape,eval_quadratic,sub_self,mul_zero])
    exact e.trans e'.symm

theorem fibre_card {f : (Base p)[X]} (z : Part f 2) :
    Nat.card (RootFibre z) + (if ∃ t : Base p,z.1.1.u = quadratic t t then 1 else 0) = 2 := by
  obtain ⟨r,hr⟩ := quadratic_has_root z.1.2.1.1 z.2
  let u := z.1.1.u.map (lift p)
  let s := -u.coeff 1-r
  have mon : u.Monic := z.1.2.1.1.map _
  have deg : u.natDegree = 2 := (z.1.2.1.1.natDegree_map _).trans z.2
  have e : u = quadratic r s := quadratic_factor mon deg hr
  have rc : Nat.card (RootFibre z) = if r=s then 1 else 2 := by
    change Nat.card {x : Ext p // u.eval x = 0} = _
    apply card_two_values
    intro x
    simp [e,eval_quadratic,mul_eq_zero,sub_eq_zero]
  rw [rc]
  by_cases h : r=s
  · have er := (repeated_base e).mp h
    simp [h,er]
  · have er : ¬∃ t : Base p,z.1.1.u = quadratic t t := fun ht => h ((repeated_base e).mpr ht)
    simp [h,er]

def markSigmaEquiv (f : (Base p)[X]) : (Σ z : Part f 2,RootFibre z) ≃ ExtMark f :=
  ⟨fun z => ⟨(z.1,z.2.1),z.2.2⟩,fun z => ⟨z.1.1,⟨z.1.2,z.2⟩⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem extension_mark_card (f : (Base p)[X]) :
    Nat.card (ExtMark f) + Nat.card (DoublePart f) = 2 * Nat.card (Part f 2) := by
  letI := reducedFinite f
  letI : Fintype (Part f 2) := Fintype.ofFinite _
  letI (z : Part f 2) : Fintype (RootFibre z) := Fintype.ofFinite _
  rw [←Nat.card_congr (markSigmaEquiv f)]
  conv_lhs =>
    lhs
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [←Nat.card_eq_fintype_card (α := RootFibre _)]
  rw [←indicator_sum (fun z : Part f 2 => ∃ t : Base p,z.1.1.u = quadratic t t),
    ←Finset.sum_add_distrib]
  calc
    _ = ∑ _z : Part f 2,2 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : ∃ t : Base p,z.1.1.u = quadratic t t
      · rw [if_pos h]
        simpa only [Nat.card_eq_fintype_card,if_pos h] using fibre_card z
      · rw [if_neg h]
        simpa only [Nat.card_eq_fintype_card,if_neg h] using fibre_card z
    _ = _ := by simp [Nat.card_eq_fintype_card,mul_comm]

abbrev InnerMark (f : (Base p)[X]) := {z : ExtMark f // IsBase z.1.2}

def innerMarkEquiv (f : (Base p)[X]) : BaseMark f ≃ InnerMark f :=
  Equiv.ofBijective (fun z =>
    ⟨⟨(z.1.1,lift p z.1.2),by rw [eval_lift,z.2,map_zero]⟩,⟨z.1.2,rfl⟩⟩) (by
    constructor
    · intro a b e
      have fst : a.1.1 = b.1.1 := congrArg (fun v : InnerMark f => v.1.1.1) e
      have snd : lift p a.1.2 = lift p b.1.2 := congrArg (fun v : InnerMark f => v.1.1.2) e
      exact Subtype.ext (Prod.ext fst (lift_injective snd))
    · rintro ⟨⟨⟨z,x⟩,root⟩,⟨r,er⟩⟩
      have rroot : z.1.1.u.eval r = 0 := by
        apply lift_injective
        rw [map_zero,←eval_lift,er]
        exact root
      exact ⟨⟨(z,r),rroot⟩,Subtype.ext (Subtype.ext (Prod.ext rfl er))⟩)

theorem mark_partition (f : (Base p)[X]) :
    Nat.card (ExtMark f) = Nat.card (BaseMark f) + Nat.card (OuterPoint f) := by
  letI := reducedFinite f
  rw [←Nat.card_congr (Equiv.sumCompl (fun z : ExtMark f => IsBase z.1.2)),Nat.card_sum]
  change Nat.card (InnerMark f) + Nat.card (OuterMark f) = _
  rw [←Nat.card_congr (innerMarkEquiv f),Nat.card_congr (outerEquiv f)]


end CantorPointCountMarks
