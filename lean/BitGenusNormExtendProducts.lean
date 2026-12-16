module

public import BitGenusNormExtension
public import BitGenusNormClear

@[expose] public section

/-! Astra 6.2. Extension of trace-order lattices commutes with products,
principal ideals, and passage from integral ideals to lattices. -/
noncomputable section
namespace BitGenusNormExtendProducts
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPIntegralTrace LPPTraceDualLattice
open LPPActualIdealClassGroups LPPCMMajorOrder BitGenusNormExtension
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
local notation "m" => rMap (p:ℤ) a b

def contract (J : RSpace p a b) : Submodule O k where
  carrier := {x | inclusion R x∈J}
  zero_mem' := by change inclusion R 0∈J; rw [map_zero]; exact J.zero_mem
  add_mem' := by
    intro x y hx hy
    change inclusion R (x+y)∈J
    rw [map_add]
    exact J.add_mem hx hy
  smul_mem' := by
    intro s x hx
    change inclusion R (s • x)∈J
    rw [Algebra.smul_def,map_mul]
    change inclusion R (realMap a b s)*inclusion R x∈J
    rw [integral]
    simpa only [Algebra.smul_def] using J.smul_mem (m s) hx

theorem extend_le (I : Submodule O k) (J : RSpace p a b) :
    extend R I≤J ↔ I≤contract R J := by
  refine ⟨fun h _ hx => h (placed R I hx),?_⟩
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

theorem extend_mul (I J : Submodule O k) : extend R (I*J)=extend R I*extend R J := by
  apply le_antisymm
  · apply (extend_le R _ _).mpr
    apply Submodule.mul_le.mpr
    intro x hx y hy
    change inclusion R (x*y)∈extend R I*extend R J
    rw [map_mul]
    exact Submodule.mul_mem_mul (placed R I hx) (placed R J hy)
  · unfold extend
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,map_mul _ _ _⟩

theorem extend_principal (x : k) :
    extend R (Submodule.span O {x})=principal (inclusion R x) := by
  apply le_antisymm
  · apply (extend_le R _ _).mpr
    apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Submodule.subset_span (Set.mem_singleton _)
  · apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact placed R _ (Submodule.subset_span (Set.mem_singleton _))

theorem extend_one : extend R (1:Submodule O k)=1 := by
  rw [Submodule.one_eq_span,extend_principal,map_one,LPPPicardNormKernel.principal_one]

def realImage (H : Ideal O) : Submodule O k := Submodule.map (Algebra.linearMap O k) H

theorem integral_image (H : Ideal O) :
    extend R (realImage H)=BitGenusNormClear.image (H.map m) := by
  apply le_antisymm
  · apply (extend_le R _ _).mpr
    rintro _ ⟨u,hu,rfl⟩
    change inclusion R (realMap a b u)∈BitGenusNormClear.image (H.map m)
    exact ⟨m u,Ideal.mem_map_of_mem m hu,(integral R u).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    let J := (extend R (realImage H)).comap (Algebra.linearMap S K)
    have bound : H.map m ≤ J := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro u hu
      change includeInt (p:ℤ) a b (m u)∈extend R (realImage H)
      rw [←integral]
      exact placed R _ ⟨u,hu,rfl⟩
    exact bound hz
end BitGenusNormExtendProducts
set_option linter.hashCommand false in
#print axioms BitGenusNormExtendProducts.integral_image
