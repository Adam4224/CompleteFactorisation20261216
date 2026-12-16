module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Exact root probabilities for a uniform coefficient vector. -/
noncomputable section
open Polynomial
namespace RootSystems

variable {K : Type*} [Field K]

/-- The order of the coefficients is increasing polynomial degree. -/
def evaluations {d r : ℕ} (s : Fin r → K) : (Fin d → K) →ₗ[K] (Fin r → K) where
  toFun c i := ∑ j : Fin d, c j * s i ^ (j:ℕ)
  map_add' a b := by ext i; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' k a := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem evaluations_onto {d r : ℕ} (s : Fin r → K) (hs : Function.Injective s) (hr : r ≤ d) :
    Function.Surjective (evaluations (d := d) s) := by
  classical
  intro y
  let f := Lagrange.interpolate Finset.univ s y
  refine ⟨fun j => f.coeff j,?_⟩
  ext i
  have ev : f.eval (s i) = y i :=
    Lagrange.eval_interpolate_at_node y hs.injOn (Finset.mem_univ i)
  change (∑ j : Fin d, f.coeff j * s i ^ (j:ℕ)) = y i
  by_cases hf : f = 0
  · simpa [hf] using ev
  have hd := Lagrange.degree_interpolate_lt y (hs.injOn : Set.InjOn s (↑(Finset.univ : Finset (Fin r))))
  change f.degree < _ at hd
  simp only [Finset.card_univ, Fintype.card_fin, degree_eq_natDegree hf, Nat.cast_lt] at hd
  rw [← ev, eval_eq_sum_range' (hd.trans_le hr)]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => f.coeff j * s i ^ j) d

/-- All fibres of a surjective linear map are translates of its zero fibre. -/
def fibreEquiv {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : V →ₗ[K] W) (hL : Function.Surjective L) (y : W) :
    {c : V // L c=y} ≃ LinearMap.ker L where
  toFun c := ⟨c.1 - (hL y).choose, by rw [LinearMap.mem_ker,map_sub,c.2,(hL y).choose_spec,sub_self]⟩
  invFun k := ⟨k.1 + (hL y).choose, by rw [map_add,LinearMap.mem_ker.mp k.2,(hL y).choose_spec,zero_add]⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_right _ _)

theorem rootFibreCard {d r p : ℕ} [Fact p.Prime] (s : Fin r → ZMod p) (hs : Function.Injective s)
    (hr : r ≤ d) (y : Fin r → ZMod p) :
    Nat.card {c : Fin d → ZMod p // evaluations s c=y} * p^r = p^d := by
  classical
  let L := evaluations (d := d) s
  have su := evaluations_onto s hs hr
  let e : (Fin d → ZMod p) ≃ ((Fin r → ZMod p) × LinearMap.ker L) :=
    (Equiv.sigmaFiberEquiv L).symm.trans ((Equiv.sigmaCongrRight (fibreEquiv L su)).trans
      (Equiv.sigmaEquivProd _ _))
  have h := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun] at h
  rw [Nat.card_congr (fibreEquiv L su _)]
  simpa [Nat.card_eq_fintype_card, ZMod.card, Nat.mul_comm] using h.symm

/-- Adding the deterministic field form and multiplying each equation by a unit preserves the index. -/
theorem affineRootCard {d r p : ℕ} [Fact p.Prime] (s : Fin r → ZMod p) (hs : Function.Injective s)
    (hr : r ≤ d) (base mult : Fin r → ZMod p) (hm : ∀ i, mult i ≠ 0) :
    Nat.card {c : Fin d → ZMod p // ∀ i, base i + mult i * evaluations s c i = 0} * p^r = p^d := by
  let rhs := fun i => -(base i)/mult i
  have eq (c : Fin d → ZMod p) :
      (∀ i, base i + mult i * evaluations s c i = 0) ↔ evaluations s c=rhs := by
    constructor
    · intro h
      funext i
      apply (eq_div_iff (hm i)).mpr
      linear_combination h i
    · intro h i
      have atI := congrFun h i
      change evaluations s c i = -(base i)/mult i at atI
      have hv := (eq_div_iff (hm i)).mp atI
      linear_combination hv
  let e := Equiv.subtypeEquivRight eq
  rw [Nat.card_congr e]
  exact rootFibreCard s hs hr rhs


def crtCoordinates {ι : Type*} [Fintype ι] (p : ι → ℕ) (cp : Pairwise fun i j => (p i).Coprime (p j)) (d : ℕ) :
    (Fin d → ZMod (∏ i,p i)) ≃ ((i : ι) → Fin d → ZMod (p i)) :=
  (Equiv.piCongrRight (fun _ : Fin d => (ZMod.prodEquivPi p cp).toEquiv)).trans
    (Equiv.piComm (fun (_ : Fin d) i => ZMod (p i)))

/-- CRT combines every distinct prime and allows any number of compatible roots at each one. -/
theorem compatibleCard {ι : Type*} [Fintype ι] (d : ℕ) (p r : ι → ℕ)
    (prime : ∀ i, Fact (p i).Prime) (cp : Pairwise fun i j => (p i).Coprime (p j))
    (s base mult : (i : ι) → Fin (r i) → ZMod (p i)) (hs : ∀ i, Function.Injective (s i))
    (hr : ∀ i, r i ≤ d) (hm : ∀ i j, mult i j ≠ 0) :
    Nat.card {c : Fin d → ZMod (∏ i,p i) // ∀ i j,
      base i j + mult i j * (∑ k : Fin d,(ZMod.prodEquivPi p cp (c k)) i * s i j ^ (k:ℕ)) = 0} *
      (∏ i,p i ^ r i) = (∏ i,p i)^d := by
  classical
  let good (i : ι) (w : Fin d → ZMod (p i)) : Prop :=
    ∀ j, base i j + mult i j * (∑ k : Fin d, w k * s i j ^ (k:ℕ)) = 0
  let ec := crtCoordinates p cp d
  let ec' : {v // ∀ i, good i (ec v i)} ≃ ((i : ι) → {w // good i w}) :=
    (ec.subtypeEquiv (fun _ => Iff.rfl)).trans Equiv.subtypePiEquivPi
  change Nat.card {v // ∀ i, good i (ec v i)} * _ = _
  rw [Nat.card_congr ec', Nat.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  letI := prime i
  exact affineRootCard (s i) (hs i) (hr i) (base i) (mult i) (hm i)

#print axioms compatibleCard
#print axioms affineRootCard
end RootSystems
