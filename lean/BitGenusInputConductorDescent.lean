module

public import LPPConductorPicardRecovery

@[expose] public section

/-! Astra 6.2. Contraction of a maximal-order ideal that has a residue
one element is invertible in the quartic order. -/
noncomputable section
namespace BitGenusInputConductorDescent

open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPPicardNormKernel LPPActualIdealClassGroups LPPConductorPicardLattice
open LPPConductorPicardExtension LPPConductorPicardRecovery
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

def shrink (M : Submodule O F) : RSpace p a b := contract R M ⊓ 1

theorem mem_shrink {M : Submodule O F} {x : CM p a b} :
    x ∈ shrink R M ↔ ∃ y : O, ι y∈M ∧ y∈fullOrder R ∧ toCM R y=x := by
  constructor
  · rintro ⟨mem,ord⟩
    change outCM R x∈M at mem
    obtain ⟨r,hr⟩ := Submodule.mem_one.mp ord
    rw [←toCM_order R r] at hr
    exact ⟨liftOrder R r,by rw [←out_toCM,hr]; exact mem,liftOrder_mem R r,hr⟩
  · rintro ⟨y,mem,⟨r,hr⟩,rfl⟩
    change liftOrder R r=y at hr
    refine ⟨?_,Submodule.mem_one.mpr ⟨r,(toCM_order R r).symm.trans (congrArg (toCM R) hr)⟩⟩
    change outCM R (toCM R y)∈M
    rwa [out_toCM]

private theorem residueOneOrder {c : O} (res : proj R c=1) : c∈fullOrder R :=
  (mem_fullResidues_iff R c).mp (res.symm ▸ (fullResidues R).one_mem)

private theorem residueZeroOrder {x : O} (res : proj R x=0) : x∈fullOrder R :=
  (mem_fullResidues_iff R x).mp (res.symm ▸ (fullResidues R).zero_mem)

theorem extend_shrink (M : Submodule O F) (integral : M≤1)
    {c : O} (mc : ι c∈M) (res : proj R c=1) : extend R (shrink R M)=M := by
  apply le_antisymm ((extend_le_iff R _ _).mpr inf_le_left)
  intro z hz
  obtain ⟨x,hx⟩ := Submodule.mem_one.mp (integral hz)
  have cc : ι c∈extend R (shrink R M) := by
    rw [←out_toCM]
    exact extend_mem R _ _ ((mem_shrink R).mpr ⟨c,mc,residueOneOrder R res,rfl⟩)
  have rem : ι ((1-c)*x)∈extend R (shrink R M) := by
    rw [← out_toCM R ((1-c)*x)]
    apply extend_mem R
    apply (mem_shrink R).mpr
    refine ⟨_,?_,residueZeroOrder R (by rw [map_mul,map_sub,map_one,res,sub_self,zero_mul]),rfl⟩
    rw [map_mul,←Algebra.smul_def]
    exact M.smul_mem _ (hx.symm ▸ hz)
  have first : ι (x*c)∈extend R (shrink R M) := by
    rw [map_mul,←Algebra.smul_def]
    exact (extend R _).smul_mem x cc
  have eq : ι (x*c)+ι ((1-c)*x)=z := by rw [←map_add,show x*c+(1-c)*x=x by ring,hx]
  exact eq ▸ (extend R _).add_mem first rem

theorem shrink_mul (M N : Submodule O F) {c : O}
    (mi : M≤1) (ni : N≤1) (mc : ι c∈M) (nc : ι c∈N) (res : proj R c=1)
    (product : M*N=Submodule.span O {ι c}) :
    shrink R M*shrink R N=principal (toCM R c) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨u,um,uo,rfl⟩ := (mem_shrink R).mp hx
    obtain ⟨v,vn,vo,rfl⟩ := (mem_shrink R).mp hy
    have mem := Submodule.mul_mem_mul um vn
    rw [product,Submodule.mem_span_singleton] at mem
    obtain ⟨r,hr⟩ := mem
    rw [Algebra.smul_def,←map_mul,←map_mul] at hr
    have eq := (IsFractionRing.injective O F) hr
    have projEq := congrArg (proj R) eq
    rw [map_mul,map_mul,res,mul_one] at projEq
    have r_order : r∈fullOrder R := (mem_fullResidues_iff R r).mp (projEq.symm ▸
      (fullResidues R).mul_mem ((mem_fullResidues_iff R u).mpr uo) ((mem_fullResidues_iff R v).mpr vo))
    obtain ⟨r',eqr⟩ := r_order
    change liftOrder R r'=r at eqr
    apply Submodule.mem_span_singleton.mpr
    refine ⟨r',?_⟩
    rw [Algebra.smul_def,←toCM_order,eqr,←map_mul,eq,map_mul]
  · apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    let P := shrink R M*shrink R N
    have cm : toCM R c∈shrink R M := (mem_shrink R).mpr ⟨c,mc,residueOneOrder R res,rfl⟩
    have cn : toCM R c∈shrink R N := (mem_shrink R).mpr ⟨c,nc,residueOneOrder R res,rfl⟩
    have cn2 : toCM R c*toCM R c∈shrink R N := by
      rw [←map_mul]
      refine (mem_shrink R).mpr
        ⟨c*c,?_,(fullOrder R).mul_mem (residueOneOrder R res) (residueOneOrder R res),rfl⟩
      rw [map_mul,←Algebra.smul_def]
      exact N.smul_mem c nc
    have c2 : toCM R c*toCM R c∈P := Submodule.mul_mem_mul cm cn
    have c3 : toCM R c*(toCM R c*toCM R c)∈P := Submodule.mul_mem_mul cm cn2
    have cMem : ι c∈M*N := by rw [product]; exact Submodule.mem_span_singleton_self _
    have shrink_mem (T : Submodule O F) (x : O) (hx : ι x∈T) :
        toCM R ((1-c)*x)∈shrink R T := by
      refine (mem_shrink R).mpr ⟨_,?_,?_,rfl⟩
      · rw [map_mul,←Algebra.smul_def]
        exact T.smul_mem (1-c) hx
      · exact residueZeroOrder R (by rw [map_mul,map_sub,map_one,res,sub_self,zero_mul])
    have lift (z : F) (hz : z∈M*N) :
        ∃ x : O, ι x=z ∧ toCM R ((1-c)^2*x)∈P := by
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        obtain ⟨u,hu⟩ := Submodule.mem_one.mp (mi hx)
        obtain ⟨v,hv⟩ := Submodule.mem_one.mp (ni hy)
        refine ⟨u*v,by rw [map_mul,hu,hv],?_⟩
        rw [show (1-c)^2*(u*v)=((1-c)*u)*((1-c)*v) by ring,map_mul]
        exact Submodule.mul_mem_mul (shrink_mem M u (hu.symm ▸ hx)) (shrink_mem N v (hv.symm ▸ hy))
      · rintro x y ⟨u,hu,hU⟩ ⟨v,hv,hV⟩
        refine ⟨u+v,by rw [map_add,hu,hv],?_⟩
        rw [mul_add,map_add]
        exact P.add_mem hU hV
    obtain ⟨x,hx,err⟩ := lift _ cMem
    have xc : x=c := (IsFractionRing.injective O F) hx
    rw [xc,map_mul,map_pow,map_sub,map_one] at err
    have add := P.sub_mem (P.add_mem (P.add_mem c2 c2) err) c3
    change toCM R c∈P
    have eq (t : CM p a b) : t*t+t*t+(1-t)^2*t-t*(t*t)=t := by ring
    rwa [eq] at add

end BitGenusInputConductorDescent

set_option linter.hashCommand false in
#print axioms BitGenusInputConductorDescent.shrink_mul
