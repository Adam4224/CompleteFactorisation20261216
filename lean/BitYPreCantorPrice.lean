module

public import BitYPreScalarAdapter
public import BitYPreScalarPrice
public import BitYPreDense
public import BitYPreResidue

@[expose] public section

/-! Price a scalar call in the linked code from a local price for guarded
addition of two reduced genus-two points. -/
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense poly)
open BitCantorDenseStep (Pair addPoint)
open BitYArithmetic (divCost)

def identityCost (n i : ℕ) : ℕ := i+divCost 1 n+60

theorem identity_tree_priced {N ρ : T} {n i : ℕ} (pos : 0<n) (h : Within N ρ (num n) i) :
    ∃ y, Within (identityTreeCode N) ρ y (identityCost n i) ∧
      RResult (PairRel n) (.ok (BitCantorDenseScalar.identity n)) y := by
  let body := zmodNatCastBody (.fst .outer) .arg
  let env := fp (num 1) body (fp (num n) (.lam body) ρ)
  have spec := identity_tree (show Realizes RN n N ρ from ⟨_,h.value,rfl⟩)
  obtain ⟨y,ref,repr⟩ := spec
  have cast := Within.positive (a := .mk (.literal (.bit false)) .arg)
    (Within.outer.left : Within (.fst .outer) env (num n) 4) pos
    (mod_apply (Within.arg : Within .arg env (num 1) 2) Within.outer.left)
  have run := Within.app (Within.app (show Within (.lam (.lam body)) ρ _ 1 from Within.lam) h Within.lam)
    (Within.literal (y := num 1)) cast
  have unit := Within.mk (Within.literal (y := .tag 0))
    (Within.mk (Within.mk (Within.mk run (Within.literal (y := .nil)))
      (Within.literal (y := .pair .nil .nil))) (Within.literal (y := .nil)))
  exact ⟨y,within_value (unit.mono (by unfold identityCost; omega)) ref,repr⟩

def AddPointPriced (add : T) (n : ℕ) (f : Dense (ZMod n)) (F : T)
    (well : Pair n → Prop) (prepare cost : ℕ) : Prop :=
  ∀ ρ, ∃ op, Within (.app (.app add (.literal (num n))) (.literal F)) ρ op prepare ∧
    PricedAddition (PairRel n) (addPoint f) op well cost

theorem scalar_call_priced {add N F A K ρ fTree aTree : T} {n k i j u v m c : ℕ}
    {f : Dense (ZMod n)} {a : Pair n} {well : Pair n → Prop}
    (hn : Within N ρ (num n) i) (hf : Within F ρ fTree j) (ha : Within A ρ aTree u)
    (hk : Within K ρ (num k) v) (repa : PairRel n a aTree)
    (pos : 0<n) (valid : well a) (unit : well (BitCantorDenseScalar.identity n))
    (closed : AdditionClosed (addPoint f) well) (operations : AddPointPriced add n f fTree well m c) :
    ∃ y, Within (.app (.app (.app (.app (scalarCode add) N) F) A) K) ρ y
      (i+j+u+v+m+identityCost n 8+scalarLoopCost k c+40) ∧
      RResult (PairRel n) (BitCantorDenseScalar.power f a k) y := by
  let body := scalarBodyCode add
  let env := fp (num k) body (fp aTree (.lam body) (fp fTree (.lam (.lam body)) (fp (num n) (.lam (.lam (.lam body))) ρ)))
  have numTree : Within (index 3) env (num n) 8 := indexed 3 rfl
  have coeffs : Within (index 2) env fTree 6 := indexed 2 rfl
  have base : Within (index 1) env aTree 4 := indexed 1 rfl
  obtain ⟨op,prep,adds⟩ := operations env
  obtain ⟨p,hp,hpcode⟩ := prep
  cases hpcode with
  | app left fLiteral eval =>
    cases fLiteral
    cases left with
    | app choose nLiteral get =>
      cases nLiteral
      have before := Within.app (Within.app (exact_cost choose) numTree (exact_cost get)) coeffs (exact_cost eval)
      obtain ⟨z,identity,zSpec⟩ := identity_tree_priced pos numTree
      obtain ⟨out,step,spec⟩ := scalar_priced zSpec repa unit valid closed adds k
      have inner : Within body env out (m+identityCost n 8+scalarLoopCost k c+30) :=
        (Within.app (Within.mk (Within.literal (y := scalarLoop)) (Within.mk before (Within.mk base identity)))
          Within.arg step).mono (by omega)
      refine ⟨out,?_,?_⟩
      · change Within (.app (.app (.app (.app (.lam (.lam (.lam (.lam body)))) N) F) A) K) ρ _ _
        exact (Within.app (Within.app (Within.app (Within.app Within.lam hn Within.lam) hf Within.lam) ha Within.lam) hk inner).mono
          (by omega)
      · simpa only [scalar_eq] using spec

theorem small_addition_closed {n p : ℕ} [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    {f : Dense (ZMod n)} (monic : (poly f).Monic) (degree : (poly f).natDegree=5) :
    AdditionClosed (addPoint f) (SmallPoint hp f) := by
  intro a b out ha hb eq
  exact add_small hp monic degree ha hb eq

end BitYPre
