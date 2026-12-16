module

public import BitGenusInputNarrowClasses
public import LPPCMCoefficients
public import LPPFixedOrder

@[expose] public section

/-! Astra 6.2. Extension of trace-order lattices to the actual quartic order
is multiplicative and reflects inclusion, including at the conductor. -/
noncomputable section
namespace BitGenusNormExtension
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPIntegralTrace LPPTraceDualLattice
open LPPActualIdealClassGroups LPPCMMajorOrder LPPCMCoefficients
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "O" => RealOrder a b
local notation "S" => LPPIntegralClass.Order p a b
local notation "k" => TraceOrder a b
local notation "K" => CM p a b
local instance : Algebra O k := realScalars a b

def inclusion : k→ₐ[ℚ]K :=
  (quarticEquiv R.large R.box R.regular).toAlgHom.comp (traceEmbed R.large R.box R.regular)

theorem integral (u : O) : inclusion R (realMap a b u)=includeInt (p:ℤ) a b (rMap (p:ℤ) a b u) := by
  let e := quarticEquiv R.large R.box R.regular
  apply e.symm.injective
  change e.symm (e (traceEmbed R.large R.box R.regular (realMap a b u)))=fullMap R _
  rw [AlgEquiv.symm_apply_apply,real_commutes]

def extend (I : Submodule O k) : RSpace p a b := Submodule.span S ((inclusion R) '' (I:Set k))

theorem placed (I : Submodule O k) {x : k} (hx : x∈I) : inclusion R x∈extend R I :=
  Submodule.subset_span ⟨x,hx,rfl⟩

private theorem unique_constant (x u v : k)
    (h : inclusion R x=inclusion R u+inclusion R v*rationalRoot p a b) : x=u := by
  let e := quarticEquiv R.large R.box R.regular
  have eq := congrArg e.symm h
  change e.symm (e _)=e.symm (e _+e _*rationalRoot p a b) at eq
  rw [map_add,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply,←quarticEquivRoot R.large R.box R.regular,AlgEquiv.symm_apply_apply] at eq
  let j := traceEmbed R.large R.box R.regular
  change j x=j u+j v*pi p a b at eq
  obtain ⟨f⟩ := complexExists p a b
  have real (z : k) : (f (j z)).im=0 := imageReal R.large R.box R.regular f ⟨z,rfl⟩
  have hIm := congrArg Complex.im (congrArg f eq)
  simp only [map_add,map_mul,Complex.add_im,Complex.mul_im,real,zero_mul,add_zero,zero_add] at hIm
  have re := (mul_eq_zero.mp hIm.symm).resolve_right (piNonreal R.large R.box f)
  have z : f (j v)=0 := Complex.ext re (real v)
  have v0 := (f.comp j).injective (z.trans (map_zero (f.comp j)).symm)
  apply j.injective
  change j x = j u
  simpa only [v0,map_zero,zero_mul,add_zero] using eq

theorem contracts (I : Submodule O k) (x : k) : inclusion R x∈extend R I ↔ x∈I := by
  refine ⟨?_,placed R I⟩
  intro hx
  let split (z : K) := ∃ u∈I, ∃ v∈I,z=inclusion R u+inclusion R v*rationalRoot p a b
  have rep : ∀ s : S, split (s • inclusion R x) := by
    refine Submodule.span_induction (p:=fun z _ => ∀ s : S, split (s • z)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y,hy,rfl⟩ s
      let u := (LPPFixedOrder.relativeBasis (p:ℤ) a b).repr s 0
      let v := (LPPFixedOrder.relativeBasis (p:ℤ) a b).repr s 1
      refine ⟨u • y,I.smul_mem _ hy,v • y,I.smul_mem _ hy,?_⟩
      simp only [Algebra.smul_def]
      change includeInt (p:ℤ) a b s*inclusion R y=
        inclusion R (realMap a b u*y)+inclusion R (realMap a b v*y)*rationalRoot p a b
      have eq : s=rMap (p:ℤ) a b u+rMap (p:ℤ) a b v*unitRoot (p:ℤ) a b :=
        LPPFixedOrder.decompose _ _ _ _
      rw [eq,map_add,map_mul,map_mul,map_mul,integral,integral]
      change (_+_*rationalRoot p a b)*_=_+_
      ring
    · intro s
      exact ⟨0,I.zero_mem,0,I.zero_mem,by simp⟩
    · intro z z' _ _ hz hz' s
      obtain ⟨u,hu,v,hv,h⟩ := hz s
      obtain ⟨u',hu',v',hv',h'⟩ := hz' s
      exact ⟨u+u',I.add_mem hu hu',v+v',I.add_mem hv hv',by rw [smul_add,h,h',map_add,map_add]; ring⟩
    · intro s z _ hz r
      simpa only [mul_smul] using hz (r*s)
  obtain ⟨u,hu,v,_,eq⟩ := rep 1
  rw [one_smul] at eq
  exact (unique_constant R x u v eq).symm ▸ hu

theorem injective : Function.Injective (extend R) := by
  intro I J h
  ext x
  rw [←contracts R I x,h,contracts]

end BitGenusNormExtension
set_option linter.hashCommand false in
#print axioms BitGenusNormExtension.contracts
