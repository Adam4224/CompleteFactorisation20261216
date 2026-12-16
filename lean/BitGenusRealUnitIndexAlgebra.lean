module

public import Mathlib.GroupTheory.Index

@[expose] public section

/-! Astra 6.2. The index identity for nested CM and real unit
subgroups, with the torsion-cardinality correction. -/
noncomputable section
namespace BitGenusRealUnitIndexAlgebra

set_option autoImplicit false

theorem unit_index {G : Type*} [CommGroup G] (U P S T : Subgroup G)
    (sP : S≤P) (sU : S≤U) (realTorsion : T⊓P≤S) :
    ((T⊓U) ⊔ S).relIndex U * U.index * Nat.card (T⊓U : Subgroup G) =
      (T⊔P).index * S.relIndex P * Nat.card T := by
  let D := T⊓U
  let N := D⊔S
  let M := T⊔P
  let H := T⊔S
  have ds : D≤T := inf_le_left
  have nU : N≤U := sup_le inf_le_right sU
  have nH : N≤H := sup_le (ds.trans le_sup_left) le_sup_right
  have hM : H≤M := sup_le le_sup_left (sP.trans le_sup_right)
  have nT : N⊓T=D := by
    apply le_antisymm
    · intro x hx
      exact ⟨hx.2,nU hx.1⟩
    · exact le_inf le_sup_left ds
  have hP : H⊓P=S := by
    apply le_antisymm
    · intro x hx
      obtain ⟨t,ht,s,hs,eq⟩ := Subgroup.mem_sup.mp hx.1
      have tp : t∈P := by
        have e : t=x*s⁻¹ := by rw [←eq,mul_assoc,mul_inv_cancel,mul_one]
        rw [e]
        exact P.mul_mem hx.2 (P.inv_mem (sP hs))
      rw [←eq]
      exact S.mul_mem (realTorsion ⟨ht,tp⟩) hs
    · exact le_inf le_sup_right sP
  have ht : T⊔N=H := by
    change T⊔(D⊔S)=T⊔S
    rw [←sup_assoc,sup_eq_left.mpr ds]
  have hp : P⊔H=M := by
    change P⊔(T⊔S)=T⊔P
    rw [sup_left_comm,sup_eq_left.mpr sP]
  have nrel : N.relIndex H=D.relIndex T := by
    rw [←ht,Subgroup.relIndex_sup_right,←Subgroup.inf_relIndex_right N T,nT]
  have hrel : H.relIndex M=S.relIndex P := by
    rw [←hp,Subgroup.relIndex_sup_right,←Subgroup.inf_relIndex_right H P,hP]
  have card : Nat.card D * D.relIndex T = Nat.card T := by
    have z := (D.subgroupOf T).card_mul_index
    change Nat.card (D.subgroupOf T)*D.relIndex T=Nat.card T at z
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe ds).toEquiv] at z
    exact z
  change N.relIndex U * U.index * Nat.card D=M.index * S.relIndex P * Nat.card T
  rw [Subgroup.relIndex_mul_index nU,←Subgroup.relIndex_mul_index (nH.trans hM),
      ←Subgroup.relIndex_mul_relIndex N H M nH hM,nrel,hrel,←card]
  ac_rfl

theorem norm_index {G H : Type*} [CommGroup G] [CommGroup H] (f : G→*H)
    (U : Subgroup G) (V : Subgroup H) (inside : U.map f≤V) :
    (U.map f).relIndex V * V.index * Nat.card f.ker =
      f.range.index * U.index * Nat.card (U⊓f.ker : Subgroup G) := by
  let T := f.ker
  let D := U⊓T
  let S := U.map f
  have range : (U⊔T).index=S.relIndex f.range := by
    rw [←Subgroup.comap_map_eq,Subgroup.index_comap]
  have rel : U.relIndex T * (U⊔T).index=U.index := by
    rw [←Subgroup.relIndex_sup_left]
    exact Subgroup.relIndex_mul_index le_sup_left
  have card : Nat.card D * U.relIndex T = Nat.card T := by
    have h := (D.subgroupOf T).card_mul_index
    change Nat.card (D.subgroupOf T)*D.relIndex T=Nat.card T at h
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show D≤T from inf_le_right)).toEquiv,
      Subgroup.inf_relIndex_right] at h
    exact h
  change S.relIndex V * V.index * Nat.card T=f.range.index * U.index * Nat.card D
  rw [Subgroup.relIndex_mul_index inside,←Subgroup.relIndex_mul_index (Subgroup.map_le_range f U),
    ←range,←card,←rel]
  ac_rfl

end BitGenusRealUnitIndexAlgebra

set_option linter.hashCommand false in
#print axioms BitGenusRealUnitIndexAlgebra.unit_index
