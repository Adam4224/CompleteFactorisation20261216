module

public import LPPActualConductor
public import LPPActualIdealClassGroups

@[expose] public section

/-! Astra 6.2. The physical conductor lattice attached to a residue
unit. Its multiplication and inversion take place in the same quartic
lattice algebra as the polarized ideal classes. -/
noncomputable section
namespace LPPConductorPicardLattice
open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPCMMajorOrder LPPIntegralTrace LPPOrderIndex LPPTraceDualLattice
open LPPPicardNormKernel LPPActualIdealClassGroups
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

def liftOrder : Order p a b→+*O :=
  (intoIntegers (LPPIntegralDiscriminant.fullBasis (p:ℤ) a b) (fullMap R)).toRingHom

def toCM : O→+*CM p a b :=
  (quarticEquiv R.large R.box R.regular).toRingEquiv.toRingHom.comp (algebraMap O (QuarticField p a b))

theorem toCM_order (x : Order p a b) :
    toCM R (liftOrder R x)=algebraMap (Order p a b) (CM p a b) x := by
  let e := quarticEquiv R.large R.box R.regular
  change e (e.symm (includeInt (p:ℤ) a b x))=includeInt (p:ℤ) a b x
  exact e.apply_symm_apply _

theorem toCM_injective : Function.Injective (toCM R) := by
  intro x y h
  apply RingOfIntegers.ext
  exact (quarticEquiv R.large R.box R.regular).injective h

theorem liftOrder_mem (x : Order p a b) : liftOrder R x∈fullOrder R := ⟨x,rfl⟩

private theorem lift_proj (q : Q) : ∃ x : O,proj R x=q :=
  LPPConductorActual.projection_surj (QuarticField p a b) (fullIndex R) q

theorem mem_fullResidues_iff (x : O) : proj R x∈fullResidues R ↔ x∈fullOrder R := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have d : x-y∈Ideal.span {(fullIndex R:O)} := Ideal.Quotient.eq.mp eq.symm
    have h := (fullOrder R).add_mem (conductorContained R d) hy
    rwa [sub_add_cancel] at h
  · intro hx
    exact ⟨x,hx,rfl⟩

def admissible (u : Qˣ) (x : O) : Prop :=
  (↑u⁻¹:Q)*proj R x∈fullResidues R

theorem admissible_iff (u : Qˣ) (x : O) :
    admissible R u x ↔ ∃ y : O,y∈fullOrder R ∧ proj R x=(u:Q)*proj R y := by
  constructor
  · rintro ⟨y,hy,eq⟩
    refine ⟨y,hy,?_⟩
    rw [eq,←mul_assoc,Units.mul_inv,one_mul]
  · rintro ⟨y,hy,eq⟩
    refine ⟨y,hy,?_⟩
    rw [eq,←mul_assoc,Units.inv_mul,one_mul]

theorem admissible_zero_residue (u : Qˣ) (x : O) (h : proj R x=0) : admissible R u x := by
  change (↑u⁻¹:Q)*proj R x∈fullResidues R
  rw [h,mul_zero]
  exact (fullResidues R).zero_mem

private theorem admissible_lift (u : Qˣ) : ∃ x : O,proj R x=(u:Q) ∧ admissible R u x := by
  obtain ⟨x,hx⟩ := lift_proj R (u:Q)
  refine ⟨x,hx,?_⟩
  change (↑u⁻¹:Q)*proj R x∈fullResidues R
  rw [hx,Units.inv_mul]
  exact (fullResidues R).one_mem

def lattice (u : Qˣ) : RSpace p a b where
  carrier := {x | ∃ y : O,admissible R u y ∧ toCM R y=x}
  zero_mem' := ⟨0,admissible_zero_residue R u 0 (map_zero _),map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x+y,?_,map_add _ _ _⟩
    change (↑u⁻¹:Q)*proj R (x+y)∈fullResidues R
    rw [map_add,mul_add]
    exact (fullResidues R).add_mem hx hy
  smul_mem' := by
    intro r _
    rintro ⟨x,hx,rfl⟩
    refine ⟨liftOrder R r*x,?_,?_⟩
    · change (↑u⁻¹:Q)*proj R (liftOrder R r*x)∈fullResidues R
      rw [map_mul,mul_left_comm]
      exact (fullResidues R).mul_mem ⟨_,liftOrder_mem R r,rfl⟩ hx
    · rw [map_mul,toCM_order,Algebra.smul_def]

theorem lift_mem_lattice (u : Qˣ) (x : O) (h : admissible R u x) : toCM R x∈lattice R u :=
  ⟨x,h,rfl⟩

theorem conductor_mem_lattice (u : Qˣ) (x : O) (h : proj R x=0) : toCM R x∈lattice R u :=
  lift_mem_lattice R u x (admissible_zero_residue R u x h)

theorem conductor_mem_product (u v : Qˣ) (x : O) (hx : proj R x=0) :
    toCM R x∈lattice R u*lattice R v := by
  obtain ⟨y,hy,yok⟩ := admissible_lift R v
  obtain ⟨z,hz⟩ := lift_proj R (↑v⁻¹:Q)
  have xz : proj R (x*z)=0 := by rw [map_mul,hx,zero_mul]
  have defect : proj R (1-z*y)=0 := by rw [map_sub,map_one,map_mul,hz,hy,Units.inv_mul,sub_self]
  have first := Submodule.mul_mem_mul (conductor_mem_lattice R u (x*z) xz) (lift_mem_lattice R v y yok)
  have second := Submodule.mul_mem_mul (conductor_mem_lattice R u x hx)
    (conductor_mem_lattice R v (1-z*y) defect)
  have eq : toCM R (x*z)*toCM R y+toCM R x*toCM R (1-z*y)=toCM R x := by
    simp only [map_mul,map_sub,map_one]
    ring
  exact eq ▸ (lattice R u*lattice R v).add_mem first second

theorem lattice_mul (u v : Qˣ) : lattice R u*lattice R v=lattice R (u*v) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [←map_mul]
    apply lift_mem_lattice
    obtain ⟨c,hc,xc⟩ := (admissible_iff R u x).mp hx
    obtain ⟨d,hd,yd⟩ := (admissible_iff R v y).mp hy
    apply (admissible_iff R (u*v) (x*y)).mpr
    refine ⟨c*d,(fullOrder R).mul_mem hc hd,?_⟩
    simp only [map_mul,Units.val_mul,xc,yd]
    ring
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨c,hc,he⟩ := (admissible_iff R (u*v) w).mp hw
    obtain ⟨x,hx,xok⟩ := admissible_lift R u
    obtain ⟨y,hy,_⟩ := admissible_lift R v
    have yok : admissible R v (y*c) :=
      (admissible_iff R v (y*c)).mpr ⟨c,hc,by rw [map_mul,hy]⟩
    have first := Submodule.mul_mem_mul (lift_mem_lattice R u x xok) (lift_mem_lattice R v (y*c) yok)
    have defect : proj R (w-x*(y*c))=0 := by
      simp only [map_sub,map_mul,Units.val_mul,he,hx,hy]
      ring
    have second := conductor_mem_product R u v (w-x*(y*c)) defect
    have eq : toCM R x*toCM R (y*c)+toCM R (w-x*(y*c))=toCM R w := by
      simp only [map_mul,map_sub]
      ring
    exact eq ▸ (lattice R u*lattice R v).add_mem first second

theorem admissible_one (x : O) : admissible R 1 x ↔ x∈fullOrder R := by
  unfold admissible
  simpa only [inv_one,Units.val_one,one_mul] using mem_fullResidues_iff R x

theorem lattice_one : lattice R 1=(1:RSpace p a b) := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨r,hr⟩ := (admissible_one R y).mp hy
    exact Submodule.mem_one.mpr ⟨r,(toCM_order R r).symm.trans (congrArg (toCM R) hr)⟩
  · intro hx
    obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hx
    rw [←toCM_order R r]
    exact lift_mem_lattice R 1 (liftOrder R r) ((admissible_one R _).mpr (liftOrder_mem R r))

def idealMap : Qˣ→*Ideals p a b where
  toFun u := Units.mkOfMulEqOne (lattice R u) (lattice R u⁻¹) (by
    rw [lattice_mul]
    simpa using lattice_one R)
  map_one' := Units.ext (lattice_one R)
  map_mul' u v := Units.ext (lattice_mul R u v).symm

def classMap : Qˣ→*PicGroup p a b :=
  (QuotientGroup.mk' (principalHom p a b).range).comp (idealMap R)

theorem spans_maximal (u : Qˣ) : Ideal.span {x : O | admissible R u x}=⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  obtain ⟨x,hx,xok⟩ := admissible_lift R u
  obtain ⟨y,hy⟩ := lift_proj R (↑u⁻¹:Q)
  let J : Ideal O := Ideal.span {x : O | admissible R u x}
  have xJ : x∈J := Ideal.subset_span xok
  have dy : proj R (1-y*x)=0 := by rw [map_sub,map_one,map_mul,hy,hx,Units.inv_mul,sub_self]
  have dJ : 1-y*x∈J := Ideal.subset_span (admissible_zero_residue R u _ dy)
  have H := J.add_mem (J.mul_mem_left y xJ) dJ
  have eq : y*x+(1-y*x)=1 := by ring
  exact eq ▸ H

end LPPConductorPicardLattice

set_option linter.hashCommand false in
#print axioms LPPConductorPicardLattice.idealMap

set_option linter.hashCommand false in
#print axioms LPPConductorPicardLattice.spans_maximal
