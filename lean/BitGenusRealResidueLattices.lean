module

public import BitGenusRealClassExtension
public import BitGenusInputFiniteLattice

@[expose] public section

/-! Astra 6.2. A normalized trace-order lattice is determined by its
residue submodule, and an invertible normalized lattice has a unit
generator in the actual quadratic conductor quotient. -/
noncomputable section
namespace BitGenusRealResidueLattices

open NumberField LPPActualPicard LPPActualConductor LPPActualIdealClassGroups
open LPPIntegralTrace LPPTraceField LPPCMMajorOrder LPPWeilFieldModel LPPWeilBox
open BitGenusInputRealConductor BitGenusInputRealConductorUnits BitGenusRealClassExtension
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => TraceOrder a b
local notation "O" => 𝓞 F
local notation "A" => RealOrder a b
local notation "B" => (realIntegers R)
local notation "C" => (realResidues R)
local notation "ι" => algebraMap O F
local instance : Algebra A F := realScalars a b

theorem residue_le : C≤B := by
  rw [←intersect_after R]
  exact inf_le_left

def residueInclusion : C→+*B := Subring.inclusion (residue_le R)

local instance residueAlgebra : Algebra C B := (residueInclusion R).toAlgebra

def reduce : O→+*B := (realProjection R).codRestrict B (fun x => ⟨_,⟨x,rfl⟩,rfl⟩)

theorem reduce_val (x : O) : ((reduce R x:B):ConductorAlgebra R)=realProjection R x := rfl

theorem integral_of_normalized (I : Submodule A F) (one : extend I=1) {x : F} (hx : x∈I) :
    ∃ r : O,ι r=x := by
  have h := extend_mem hx
  rw [one] at h
  exact Submodule.mem_one.mp h

theorem kernel_inside (I : Submodule A F) (one : extend I=1) {x : O} (hx : reduce R x=0) :
    ι x∈I := by
  have w : (1:F)∈extend I := by
    rw [one]
    exact Submodule.one_le.mp le_rfl
  have step (z : F) (hz : z∈extend I) : ∀ k : O, reduce R k=0 → ι k*z∈I := by
    unfold extend at hz
    refine Submodule.span_induction (p := fun z _ => ∀ k : O, reduce R k=0 → ι k*z∈I)
      ?_ ?_ ?_ ?_ hz
    · intro m hm k hk
      have red : realProjection R k∈C := by
        have eq := congrArg (fun z : B => (z:ConductorAlgebra R)) hk
        change realProjection R k=0 at eq
        rw [eq]
        exact (realResidues R).zero_mem
      obtain ⟨r,hr⟩ := (mem_realResidues_iff R k).mp red
      rw [←hr,traceLift_commutes,←Algebra.smul_def]
      exact I.smul_mem _ hm
    · intro k _
      rw [mul_zero]
      exact I.zero_mem
    · intro y z _ _ hy hz k hk
      rw [mul_add]
      exact I.add_mem (hy k hk) (hz k hk)
    · intro r y _ hy k hk
      rw [Algebra.smul_def,←mul_assoc,←map_mul]
      exact hy (k*r) (by rw [map_mul,hk,zero_mul])
  simpa only [mul_one] using step 1 w x hx

def residues (I : Submodule A F) : Submodule C B where
  carrier := {z | ∃ x : O, ι x∈I ∧ reduce R x=z}
  zero_mem' := ⟨0,by rw [map_zero]; exact I.zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [map_add]; exact I.add_mem hx hy,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    have mem : (c:ConductorAlgebra R) ∈ ((realProjection R).comp (traceLift a b)).range :=
      (congrArg (fun D : Subring (ConductorAlgebra R) => (c:ConductorAlgebra R) ∈ D)
        (realResidues_eq_range R)).mp c.property
    obtain ⟨r,hr⟩ := mem
    have reduction : reduce R (traceLift a b r)=residueInclusion R c := Subtype.ext hr
    refine ⟨traceLift a b r*x,?_,?_⟩
    · rw [map_mul,traceLift_commutes,←Algebra.smul_def]
      exact I.smul_mem r hx
    · rw [map_mul,reduction,Algebra.smul_def]
      rfl

theorem residue_mem_iff (I : Submodule A F) (one : extend I=1) (x : O) :
    reduce R x∈residues R I ↔ ι x∈I := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have sub : reduce R (x-y)=0 := by rw [map_sub,eq,sub_self]
    have h := kernel_inside R I one sub
    rw [map_sub] at h
    simpa only [sub_add_cancel] using I.add_mem h hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem inverse_normalized (I : RealIdeals a b) (one : extend (I:Submodule A F)=1) :
    extend (↑I⁻¹:Submodule A F)=1 := by
  have e := extend_mul (I:Submodule A F) (↑I⁻¹:Submodule A F)
  have inv : (I:Submodule A F)*(↑I⁻¹:Submodule A F)=1 := I.val_inv
  rw [inv,extend_one,one,one_mul] at e
  exact e.symm

theorem residues_inverse (I : RealIdeals a b) (one : extend (I:Submodule A F)=1) :
    residues R (I:Submodule A F)*residues R (↑I⁻¹:Submodule A F)=1 := by
  have oneInv := inverse_normalized I one
  have inv : (I:Submodule A F)*(↑I⁻¹:Submodule A F)=1 := I.val_inv
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have h : ι (x*y) ∈ (1:Submodule A F) := by
      rw [map_mul,←inv]
      exact Submodule.mul_mem_mul hx hy
    obtain ⟨r,hr⟩ := Submodule.mem_one.mp h
    have e : traceLift a b r=x*y := (IsFractionRing.injective O F) ((traceLift_commutes r).trans hr)
    have red := (mem_realResidues_iff R _).mpr ⟨r,e⟩
    refine Submodule.mem_one.mpr ⟨⟨realProjection R (x*y),red⟩,?_⟩
    apply Subtype.ext
    exact map_mul (realProjection R) x y
  · apply Submodule.one_le.mpr
    have mem : (1:F)∈(I:Submodule A F)*(↑I⁻¹:Submodule A F) := by
      rw [inv]
      exact Submodule.one_le.mp le_rfl
    have lift (z : F) (hz : z∈(I:Submodule A F)*(↑I⁻¹:Submodule A F)) :
        ∃ x : O, ι x=z ∧ reduce R x∈
          residues R (I:Submodule A F)*residues R (↑I⁻¹:Submodule A F) := by
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        obtain ⟨u,hu⟩ := integral_of_normalized _ one hx
        obtain ⟨v,hv⟩ := integral_of_normalized _ oneInv hy
        refine ⟨u*v,by rw [map_mul,hu,hv],?_⟩
        rw [map_mul]
        exact Submodule.mul_mem_mul ⟨u,hu.symm ▸ hx,rfl⟩ ⟨v,hv.symm ▸ hy,rfl⟩
      · rintro x y ⟨u,hu,hU⟩ ⟨v,hv,hV⟩
        refine ⟨u+v,by rw [map_add,hu,hv],?_⟩
        rw [map_add]
        exact Submodule.add_mem _ hU hV
    obtain ⟨x,hx,hr⟩ := lift 1 mem
    have x1 : x=1 := (IsFractionRing.injective O F) (hx.trans (map_one _).symm)
    simpa only [x1,map_one] using hr

theorem residue_unit_generator (I : RealIdeals a b) (one : extend (I:Submodule A F)=1) :
    ∃ u : Bˣ, residues R (I:Submodule A F)=Submodule.span C {(u:B)} := by
  letI : Finite (ConductorAlgebra R) := quotientFinite R
  letI : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  have inj : Function.Injective (algebraMap C B) := fun _ _ e =>
    Subtype.ext (congrArg (fun z : B => (z:ConductorAlgebra R)) e)
  exact BitGenusInputFiniteLattice.unitGenerator inj _ _ (residues_inverse R I one)

end BitGenusRealResidueLattices

set_option linter.hashCommand false in
#print axioms BitGenusRealResidueLattices.residue_unit_generator
