module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Initial square roots by prime-field linear algebra. -/
open Polynomial Finset
open scoped Classical
namespace FiniteRootSeeds

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E] [CharP E p]

theorem fixedField (z : E) (hz : z^p=z) : ∃ c : ZMod p, algebraMap (ZMod p) E c=z := by
  classical
  let f : E[X] := X^p-X
  let image := Finset.univ.image (algebraMap (ZMod p) E)
  have hp := (Fact.out : p.Prime).one_lt
  have nz : f≠0 := Polynomial.X_pow_sub_X_ne_zero hp
  have member (x : E) (h : x^p=x) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    simp only [f,eval_sub,eval_pow,eval_X,sub_eq_zero,h]
  have sub : image ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    apply member
    rw [← map_pow,ZMod.pow_card]
  have ci : image.card=p := by
    rw [show image=univ.image (algebraMap (ZMod p) E) from rfl,
      card_image_of_injective _ (algebraMap (ZMod p) E).injective,card_univ,ZMod.card]
  have cr := f.roots.toFinset_card_le.trans (card_roots' f)
  have deg : f.natDegree=p := Polynomial.natDegree_X_pow_sub_X hp
  have eq := eq_of_subset_of_card_le sub (ci.symm ▸ deg ▸ cr)
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp (show z ∈ image by rw [eq]; exact member _ hz)
  exact ⟨c,hc⟩

/-- When T is a square with root s, multiplication by s identifies the
fixed vectors of the twisted Frobenius with the prime field. -/
theorem twistedFixed (T s v : E) (k : ℕ) (odd : p=2*k+1) (hs : s≠0) (sq : s^2=T) :
    v^p*T^k=v ↔ (v*s)^p=v*s := by
  have sp : s^p=T^k*s := by rw [odd,pow_succ,pow_mul,sq]
  rw [mul_pow,sp,← mul_assoc,mul_left_inj' hs]

noncomputable def operator (T : E) (k : ℕ) : E →ₗ[ZMod p] E where
  toFun v := v^p*T^k-v
  map_add' u v := by rw [add_pow_char]; ring
  map_smul' c v := by
    simp only [Algebra.smul_def,mul_pow,RingHom.id_apply,← map_pow,ZMod.pow_card]
    ring

theorem nonzeroKernel (T s : E) (k : ℕ) (odd : p=2*k+1) (hs : s≠0) (sq : s^2=T) :
    ∃ v ∈ LinearMap.ker (operator T k : E →ₗ[ZMod p] E), v≠0 := by
  refine ⟨s⁻¹,?_,inv_ne_zero hs⟩
  apply LinearMap.mem_ker.mpr
  change (s⁻¹)^p*T^k-s⁻¹=0
  apply sub_eq_zero.mpr
  apply (twistedFixed T s _ k odd hs sq).mpr
  rw [inv_mul_cancel₀ hs,one_pow]

/-- Scan only p base-field scalars for each irreducible component. -/
noncomputable def seeds (T v : E) : Finset E :=
  (univ.filter (fun c : ZMod p => (algebraMap (ZMod p) E c)^2=v^2*T)).image
    (fun c => algebraMap (ZMod p) E c/v)

theorem allSeeds (T s v : E) (k : ℕ) (odd : p=2*k+1) (hs : s≠0) (sq : s^2=T)
    (hv : v≠0) (ker : v ∈ LinearMap.ker (operator T k : E →ₗ[ZMod p] E)) :
    s ∈ seeds (p:=p) T v := by
  have eq : v^p*T^k=v := sub_eq_zero.mp (LinearMap.mem_ker.mp ker)
  obtain ⟨c,hc⟩ := fixedField (p:=p) (v*s) ((twistedFixed T s v k odd hs sq).mp eq)
  apply Finset.mem_image.mpr
  refine ⟨c,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [hc,mul_pow,sq]
  · rw [hc]; field_simp

theorem seedSound (T v : E) (hv : v≠0) {x : E} (hx : x ∈ seeds (p:=p) T v) : x^2=T := by
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
  have hh := (Finset.mem_filter.mp hc).2
  rw [div_pow,hh]; field_simp

theorem atMostTwo (T v : E) (hv : v≠0) : (seeds (p:=p) T v).card≤2 := by
  classical
  let f : E[X] := X^2-C T
  have d : f.natDegree=2 := natDegree_X_pow_sub_C T
  have nz : f≠0 := X_pow_sub_C_ne_zero (by decide : 0<2) _
  have h := Polynomial.card_le_degree_of_subset_roots (p:=f) (Z:=seeds (p:=p) T v) (by
    intro x hx
    rw [mem_roots nz,IsRoot.def]
    simp only [f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact seedSound T v hv hx)
  exact h.trans d.le

#print axioms allSeeds
#print axioms nonzeroKernel
#print axioms atMostTwo
end FiniteRootSeeds
