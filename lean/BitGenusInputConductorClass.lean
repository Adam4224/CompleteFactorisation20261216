module

public import BitGenusInputConductorDescent
public import BitGenusInputConductorExact
public import LPPConductorPicardKernel

@[expose] public section

/-! Astra 6.2. Every maximal-order class has an invertible representative
in the quartic order. Finite prime avoidance makes the maximal lattice
coprime to the physical conductor before contracting it. -/
noncomputable section
namespace BitGenusInputConductorClass

open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPCMMajorOrder LPPConductorPicardKernel
open LPPPicardNormKernel LPPActualIdealClassGroups LPPConductorPicardLattice
open LPPConductorPicardExtension BitGenusInputConductorDescent
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => QuarticField p a b
local notation "O" => 𝓞 F
local notation "Q" => ConductorAlgebra R
local notation "ι" => algebraMap O F
local notation "LatticeUnits" => (Submodule O F)ˣ

private def spanUnit (v : F) (v0 : v≠0) : LatticeUnits :=
  Units.mkOfMulEqOne (Submodule.span O {v}) (Submodule.span O {v⁻¹}) (by
    rw [Submodule.span_mul_span,Set.singleton_mul_singleton,mul_inv_cancel₀ v0,Submodule.one_eq_span])

private theorem nonzero_mem (U : LatticeUnits) : ∃ x ∈ (U:Submodule O F), x≠0 := by
  by_contra! h
  have bot : (U:Submodule O F)=⊥ := le_bot_iff.mp (fun x hx=>(Submodule.mem_bot O).mpr (h x hx))
  have e := U.val_inv
  rw [bot,Submodule.bot_mul] at e
  have one : (1:F)∈(1:Submodule O F) := Submodule.one_le.mp le_rfl
  exact one_ne_zero ((Submodule.mem_bot O).mp (e.symm ▸ one))

theorem rescale (U : LatticeUnits) :
    ∃ v : F, v≠0 ∧ ∃ c : O, c≠0 ∧ proj R c=1 ∧
      ι c ∈ (U:Submodule O F)*Submodule.span O {v} ∧
      (U:Submodule O F)*Submodule.span O {v}≤1 := by
  classical
  let π := proj R
  have surj : Function.Surjective π := LPPConductorActual.projection_surj F (fullIndex R)
  letI : Finite Q := quotientFinite R
  have finite : Set.Finite {M : Ideal Q | M.IsMaximal} := Set.toFinite _
  let s := finite.toFinset.image (Ideal.comap π)
  have maximal (M : Ideal O) (hM : M∈s) : M.IsMaximal := by
    obtain ⟨N,hN,rfl⟩ := Finset.mem_image.mp hM
    letI : N.IsMaximal := finite.mem_toFinset.mp hN
    exact Ideal.comap_isMaximal_of_surjective π surj
  have member (M : Ideal O) (max : M.IsMaximal) (ker : RingHom.ker π≤M) : M∈s := by
    have pre : (M.map π).comap π=M := by
      rw [Ideal.comap_map_of_surjective π surj]
      change M ⊔ RingHom.ker π=M
      exact sup_eq_left.mpr ker
    have maximalMap : (M.map π).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective π surj max with top|h
      · exact False.elim (max.ne_top (by rw [←pre,top,Ideal.comap_top]))
      · exact h
    exact Finset.mem_image.mpr ⟨M.map π,finite.mem_toFinset.mpr maximalMap,pre⟩
  obtain ⟨v,hv,avoid⟩ := BitGenusInputFiniteLattice.exists_away
    (IsFractionRing.injective O F) _ _ U.val_inv s maximal
  have take : ∃ v ∈ (↑U⁻¹:Submodule O F), v≠0 ∧ ∀ M∈s,
      ∃ x ∈ (U:Submodule O F), x*v∉Submodule.map (Algebra.linearMap O F) M := by
    by_cases v0 : v=0
    · obtain ⟨w,hw,w0⟩ := nonzero_mem U⁻¹
      refine ⟨w,hw,w0,?_⟩
      intro M hM
      obtain ⟨x,_,hn⟩ := avoid M hM
      exact False.elim (hn (by rw [v0,mul_zero]; exact Submodule.zero_mem _))
    · exact ⟨v,hv,v0,avoid⟩
  obtain ⟨v,hv,v0,avoid⟩ := take
  let T := (U:Submodule O F)*Submodule.span O {v}
  let D : Ideal O := Submodule.comap (Algebra.linearMap O F) T
  have int : T≤1 := by
    rw [←U.val_inv]
    exact mul_le_mul_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)) (U : Submodule O F)
  have top : D ⊔ RingHom.ker π=⊤ := by
    by_contra neq
    obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal _ neq
    have dm : D≤M := le_sup_left.trans le
    have km : RingHom.ker π≤M := le_sup_right.trans le
    obtain ⟨x,hx,hn⟩ := avoid M (member M hM km)
    have inside : x*v∈T := Submodule.mul_mem_mul hx (Submodule.mem_span_singleton_self v)
    obtain ⟨d,hd⟩ := Submodule.mem_one.mp (int inside)
    have dD : d∈D := by
      change ι d∈T
      rwa [hd]
    exact hn (Submodule.mem_map.mpr ⟨d,dm dD,hd⟩)
  have one : (1:O) ∈ D ⊔ RingHom.ker π := (Ideal.eq_top_iff_one _).mp top
  obtain ⟨c,hc,d,hd,sum⟩ := Submodule.mem_sup.mp one
  have res : π c=1 := by
    have e := congrArg π sum
    simpa only [map_add,RingHom.mem_ker.mp hd,map_one,add_zero] using e
  by_cases c0 : c=0
  · have zeroOne : (0:Q)=1 := by simpa only [c0,map_zero] using res
    obtain ⟨x,hx,x0⟩ := nonzero_mem U
    have inside : x*v∈T := Submodule.mul_mem_mul hx (Submodule.mem_span_singleton_self v)
    obtain ⟨y,hy⟩ := Submodule.mem_one.mp (int inside)
    have y0 : y≠0 := by
      intro zero
      rw [zero,map_zero] at hy
      exact mul_ne_zero x0 v0 hy.symm
    have yres : π y=1 := by
      calc
        π y = π y*1 := (mul_one _).symm
        _ = 1 := by rw [←zeroOne,mul_zero]
    exact ⟨v,v0,y,y0,yres,hy.symm ▸ inside,int⟩
  · exact ⟨v,v0,c,c0,res,hc,int⟩

theorem surjective : Function.Surjective (classExtension R) := by
  intro z
  obtain ⟨K,rfl⟩ := ClassGroup.mk0_surjective z
  let f := (FractionalIdeal.coeSubmoduleHom O⁰ F).toMonoidHom
  let U : LatticeUnits := Units.map f (FractionalIdeal.mk0 F K)
  obtain ⟨v,v0,c,c0,res,mc,mi⟩ := rescale R U
  let V := U*spanUnit v v0
  let N := (↑V⁻¹:Submodule O F)*Submodule.span O {ι c}
  have inv : (V:Submodule O F)*(↑V⁻¹:Submodule O F)=1 := V.val_inv
  have inv' : (↑V⁻¹:Submodule O F)*(V:Submodule O F)=1 := V.inv_val
  have nc : ι c∈N := by
    have one : (1:F)∈(↑V⁻¹:Submodule O F) := by
      have h := mul_le_mul_left (show (V:Submodule O F)≤1 from mi) (↑V⁻¹:Submodule O F)
      rw [inv,one_mul] at h
      exact Submodule.one_le.mp h
    simpa only [one_mul] using Submodule.mul_mem_mul one (Submodule.mem_span_singleton_self (ι c))
  have ni : N≤1 := by
    have contained : Submodule.span O {ι c}≤(V:Submodule O F) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mc)
    have h := mul_le_mul_right contained (↑V⁻¹:Submodule O F)
    rwa [inv'] at h
  have prod : (V:Submodule O F)*N=Submodule.span O {ι c} := by
    dsimp only [N]
    rw [←mul_assoc,inv,one_mul]
  have h := shrink_mul R (V:Submodule O F) N mi ni mc nc res prod
  let e := quarticEquiv R.large R.box R.regular
  let wc : (CM p a b)ˣ := Units.map e.toRingEquiv.toRingHom.toMonoidHom
    (Units.mk0 (ι c) (fun h=>c0 ((IsFractionRing.injective O F) (h.trans (map_zero _).symm))))
  have unit : IsUnit (shrink R (V:Submodule O F)) :=
    isUnit_of_mul_isUnit_left (show IsUnit (shrink R (V:Submodule O F)*shrink R N) from
      h.symm ▸ (principalIdeal wc).isUnit)
  refine ⟨(unit.unit:Ideals p a b),?_⟩
  have ext : extendIdeal R (unit.unit:Ideals p a b)=V := Units.ext (by
    change extend R (unit.unit:RSpace p a b)=(V:Submodule O F)
    rw [unit.unit_spec]
    exact extend_shrink R (V:Submodule O F) mi mc res)
  change ClassGroup.mk _ (fractionalUnits (extendIdeal R (unit.unit:Ideals p a b)))=ClassGroup.mk0 K
  rw [ext,show V=U*spanUnit v v0 from rfl,map_mul,map_mul]
  have base : fractionalUnits U=FractionalIdeal.mk0 F K := by
    apply Units.ext
    exact FractionalIdeal.coeToSubmodule_injective rfl
  have principal : ClassGroup.mk _ (fractionalUnits (spanUnit v v0))=1 :=
    ClassGroup.mk_eq_one_iff.mpr ⟨⟨v,rfl⟩⟩
  rw [base,ClassGroup.mk_mk0,principal,mul_one]

theorem class_cardinality :
    Nat.card (PicGroup p a b) *
      Nat.card ((maximalReduction R).range ⊔ (orderReduction R).range : Subgroup Qˣ) =
      Nat.card (ClassGroup O) * Nat.card Qˣ := by
  have range_eq : Nat.card (classExtension R).range = Nat.card (ClassGroup O) :=
    Nat.card_congr (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun y => by
      obtain ⟨x,rfl⟩ := surjective R y
      exact ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩⟩)
  have ext := (classExtension R).ker.card_mul_index
  rw [Subgroup.index_ker] at ext
  change Nat.card (classExtension R).ker * Nat.card (classExtension R).range =
    Nat.card (PicGroup p a b) at ext
  rw [range_eq] at ext
  have residue := (classMap R).ker.card_mul_index
  rw [Subgroup.index_ker] at residue
  change Nat.card (classMap R).ker * Nat.card (classMap R).range = Nat.card Qˣ at residue
  rw [exact_at_residue,BitGenusInputConductorExact.exact_at_class] at residue
  rw [←ext,←residue]
  ac_rfl

end BitGenusInputConductorClass

set_option linter.hashCommand false in
#print axioms BitGenusInputConductorClass.surjective
set_option linter.hashCommand false in
#print axioms BitGenusInputConductorClass.class_cardinality
