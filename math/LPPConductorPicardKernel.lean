module

public import LPPConductorPicardLattice

@[expose] public section

/-! Astra 6.2. The kernel of the physical conductor class map is the
product of the images of maximal units and units of the residue order. -/
noncomputable section
namespace LPPConductorPicardKernel
open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPCMMajorOrder LPPPicardNormKernel LPPActualIdealClassGroups
open LPPConductorPicardLattice
open scoped Polynomial
set_option maxHeartbeats 12000000
set_option maxRecDepth 15500
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "O" => 𝓞 (QuarticField p a b)
local notation "Q" => ConductorAlgebra R

def maximalReduction : Oˣ→*Qˣ := Units.map (proj R).toMonoidHom

def orderReduction : (fullResidues R)ˣ→*Qˣ := Units.map (fullResidues R).subtype.toMonoidHom

private theorem admissible_orderReduction (u : (fullResidues R)ˣ) (x : O) :
    admissible R (orderReduction R u) x ↔ admissible R 1 x := by
  rw [admissible_one,←mem_fullResidues_iff R x]
  change (↑(orderReduction R u)⁻¹:Q)*proj R x∈fullResidues R ↔ _
  constructor
  · intro h
    have val : (orderReduction R u:Q)∈fullResidues R := (u:fullResidues R).property
    have h' := (fullResidues R).mul_mem val h
    rwa [←mul_assoc,Units.mul_inv,one_mul] at h'
  · intro h
    exact (fullResidues R).mul_mem ((↑u⁻¹:fullResidues R).property) h

theorem lattice_orderReduction (u : (fullResidues R)ˣ) : lattice R (orderReduction R u)=1 := by
  rw [←lattice_one R]
  apply Submodule.ext
  intro x
  change (∃ y : O,admissible R (orderReduction R u) y ∧ toCM R y=x) ↔
    (∃ y : O,admissible R 1 y ∧ toCM R y=x)
  simp only [admissible_orderReduction]

theorem lattice_maximalReduction (w : Oˣ) :
    lattice R (maximalReduction R w)=principal (toCM R (w:O)) := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have h : (↑w⁻¹:O)*z∈fullOrder R := by
      apply (mem_fullResidues_iff R _).mp
      rw [map_mul]
      exact hz
    obtain ⟨r,hr⟩ := h
    change liftOrder R r=(↑w⁻¹:O)*z at hr
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r,?_⟩
    rw [Algebra.smul_def,←toCM_order R r,hr,←map_mul,mul_right_comm,Units.inv_mul,one_mul]
  · intro hx
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨liftOrder R r*(w:O),?_,?_⟩
    · apply (admissible_iff R (maximalReduction R w) _).mpr
      refine ⟨liftOrder R r,liftOrder_mem R r,?_⟩
      change proj R (liftOrder R r*(w:O))=proj R (w:O)*proj R (liftOrder R r)
      rw [map_mul,mul_comm]
    · rw [map_mul,toCM_order R r,←Algebra.smul_def]
      exact hr

private theorem classMap_principal (u : Qˣ) : classMap R u=1 ↔
    ∃ w : (CM p a b)ˣ,lattice R u=principal (w:CM p a b) := by
  change ((idealMap R u : Ideals p a b) : PicGroup p a b)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(congrArg Units.val hw).symm⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,Units.ext hw.symm⟩

theorem classMap_orderReduction (u : (fullResidues R)ˣ) : classMap R (orderReduction R u)=1 := by
  apply (classMap_principal R _).mpr
  exact ⟨1,(lattice_orderReduction R u).trans principal_one.symm⟩

theorem classMap_maximalReduction (u : Oˣ) : classMap R (maximalReduction R u)=1 := by
  apply (classMap_principal R _).mpr
  exact ⟨Units.map (toCM R).toMonoidHom u,lattice_maximalReduction R u⟩

theorem classMap_eq_one_iff (u : Qˣ) : classMap R u=1 ↔
    ∃ w : Oˣ,∃ d : (fullResidues R)ˣ,maximalReduction R w*orderReduction R d=u := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (classMap_principal R u).mp h
    have w_mem : (w:CM p a b)∈lattice R u := by
      rw [hw]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c,cu,cw⟩ := w_mem
    have factor (y : O) (hy : admissible R u y) : ∃ r : Order p a b,c*liftOrder R r=y := by
      have hy' : toCM R y∈principal (w:CM p a b) := hw ▸ lift_mem_lattice R u y hy
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hy'
      refine ⟨r,toCM_injective R ?_⟩
      rw [map_mul,toCM_order R r,cw,mul_comm,←Algebra.smul_def]
      exact hr
    have contains : Ideal.span {x : O | admissible R u x}≤Ideal.span ({c}:Set O) := by
      apply Ideal.span_le.mpr
      intro y hy
      obtain ⟨r,hr⟩ := factor y hy
      exact Ideal.mem_span_singleton.mpr ⟨liftOrder R r,hr.symm⟩
    rw [spans_maximal] at contains
    have cUnit : IsUnit c := Ideal.span_singleton_eq_top.mp (top_le_iff.mp contains)
    let v := cUnit.unit
    have vc : (v:O)=c := cUnit.unit_spec
    obtain ⟨x,hx⟩ := LPPConductorActual.projection_surj (QuarticField p a b) (fullIndex R) (u:Q)
    have xu : admissible R u x := (admissible_iff R u x).mpr ⟨1,(fullOrder R).one_mem,by rw [hx,map_one,mul_one]⟩
    obtain ⟨r,rx⟩ := factor x xu
    have red : (u:Q)=proj R c*proj R (liftOrder R r) := by rw [←map_mul,rx,hx]
    let z := (maximalReduction R v)⁻¹*u
    have zmem : (z:Q)∈fullResidues R := by
      have e : (z:Q)=proj R (liftOrder R r) := by
        have red' : (u:Q)=(maximalReduction R v:Q)*proj R (liftOrder R r) := by
          change (u:Q)=proj R (v:O)*proj R (liftOrder R r)
          rw [vc,←red]
        change (↑(maximalReduction R v)⁻¹:Q)*(u:Q)=_
        rw [red',←mul_assoc,Units.inv_mul,one_mul]
      rw [e]
      exact (mem_fullResidues_iff R _).mpr (liftOrder_mem R r)
    have izmem : (↑z⁻¹:Q)∈fullResidues R := by
      change (↑(u⁻¹*maximalReduction R v):Q)∈fullResidues R
      rw [Units.val_mul]
      change (↑u⁻¹:Q)*proj R (v:O)∈fullResidues R
      rw [vc]
      exact cu
    let d : (fullResidues R)ˣ :=
      { val := ⟨(z:Q),zmem⟩
        inv := ⟨(↑z⁻¹:Q),izmem⟩
        val_inv := Subtype.ext (Units.mul_inv z)
        inv_val := Subtype.ext (Units.inv_mul z) }
    have dz : orderReduction R d=z := Units.ext rfl
    exact ⟨v,d,by rw [dz]; simp [z,mul_assoc]⟩
  · rintro ⟨w,d,rfl⟩
    rw [map_mul,classMap_maximalReduction,classMap_orderReduction,one_mul]

theorem exact_at_residue : (classMap R).ker=(maximalReduction R).range⊔(orderReduction R).range := by
  apply Subgroup.ext
  intro u
  change classMap R u=1 ↔ u∈(maximalReduction R).range⊔(orderReduction R).range
  rw [classMap_eq_one_iff,Subgroup.mem_sup]
  constructor
  · rintro ⟨w,d,h⟩
    exact ⟨maximalReduction R w,⟨w,rfl⟩,orderReduction R d,⟨d,rfl⟩,h⟩
  · rintro ⟨_,⟨w,rfl⟩,_,⟨d,rfl⟩,h⟩
    exact ⟨w,d,h⟩

end LPPConductorPicardKernel

set_option linter.hashCommand false in
#print axioms LPPConductorPicardKernel.exact_at_residue
