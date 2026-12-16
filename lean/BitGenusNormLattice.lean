module

public import BitGenusNormPhysical
public import BitGenusNormExtendProducts
public import BitGenusNormConjugation
public import BitGenusNormFixedUnits

@[expose] public section

/-! Astra 6.2. The relative norm of invertible lattices over the
physical nonmaximal quadratic extension is an actual real ideal. -/
noncomputable section
namespace BitGenusNormLattice
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPTraceDualLattice LPPIntegralTrace
open LPPActualIdealClassGroups LPPPicardNormKernel
open BitGenusNormExtension BitGenusNormExtendProducts BitGenusNormConjugation
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "O" => RealOrder a b
local notation "S" => LPPIntegralClass.Order p a b
local notation "k" => TraceOrder a b
local notation "K" => CM p a b
local instance : Algebra O k := realScalars a b

theorem exists_lattice (I : Ideals p a b) :
    ∃ M : Submodule O k, extend R M=product (I:RSpace p a b) := by
  obtain ⟨d,hd,J,hJ,hNorm⟩ := BitGenusNormPhysical.cleared_norm R I
  let u : kˣ := Units.mk0 (d:k) (Int.cast_ne_zero.mpr hd)
  let c := Units.map (inclusion R).toMonoidHom u
  have c_eq : (c:K)=(d:K) := map_intCast (inclusion R) d
  let H := BitGenusNormIdeals.normIdeal (LPPQuadraticOrder.gen a b) (zMap a b (p:ℤ)) J
  have cleared : extend R (realImage H)=product (dilation c (I:RSpace p a b)) := by
    rw [integral_image]
    change BitGenusNormClear.image _=product (principal (c:K)*(I:RSpace p a b))
    rw [c_eq,←hJ]
    exact hNorm
  let v := u*u
  have scale : scalarNorm c=Units.map (inclusion R).toMonoidHom v := by
    apply Units.ext
    change inclusion R (u:k)*bar p a b (inclusion R (u:k))=inclusion R ((u:k)*(u:k))
    rw [BitGenusNormFixedUnits.fixed,map_mul]
  let N := realPrincipalHom a b v
  have EN : extend R (N:Submodule O k)=principal (scalarNorm c:K) := by
    rw [scale]
    exact extend_principal R (v:k)
  rw [product_dilation,←EN] at cleared
  refine ⟨(↑N⁻¹:Submodule O k)*realImage H,?_⟩
  have cancels : (↑N⁻¹:Submodule O k)*(N:Submodule O k)=1 := N.inv_val
  rw [extend_mul,cleared,←mul_assoc,←extend_mul,cancels,extend_one,one_mul]

def normLattice (I : Ideals p a b) : Submodule O k := (exists_lattice R I).choose

theorem norm_extends (I : Ideals p a b) :
    extend R (normLattice R I)=product (I:RSpace p a b) := (exists_lattice R I).choose_spec

def latticeHom : Ideals p a b→*Submodule O k where
  toFun := normLattice R
  map_one' := by
    apply BitGenusNormExtension.injective R
    rw [norm_extends,Units.val_one,map_one,extend_one]
  map_mul' I J := by
    apply BitGenusNormExtension.injective R
    rw [extend_mul,norm_extends,norm_extends,norm_extends,Units.val_mul,map_mul]

def norm : Ideals p a b→*RealIdeals a b := (latticeHom R).toHomUnits

theorem norm_spec (I : Ideals p a b) :
    extend R (norm R I:Submodule O k)=product (I:RSpace p a b) := norm_extends R I
end BitGenusNormLattice
set_option linter.hashCommand false in
#print axioms BitGenusNormLattice.norm_spec
