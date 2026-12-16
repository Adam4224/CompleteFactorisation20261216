module

public import LPPActualFrobenius
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

/-! Astra 6.2. A residue field of degree d has d actual embeddings and
Frobenius cycles through those embeddings with period exactly d. -/
noncomputable section
namespace LPPFiniteFieldFrobeniusOrbit
open LPPActualFrobenius Polynomial
open scoped Polynomial
set_option maxHeartbeats 9400000
set_option maxRecDepth 14000

variable {q : ℕ} [Fact q.Prime]
variable (F : Type*) [Field F] [Finite F] [CharP F q]

local instance : Algebra (ZMod q) F := ZMod.algebra F q
local instance : CharP (Closure q) q :=
  charP_of_injective_algebraMap' (ZMod q) (A := Closure q) q

def homEquiv : (F→+*Closure q) ≃ (F→ₐ[ZMod q] Closure q) where
  toFun f :=
    { toRingHom := f
      commutes' := by
        intro z
        have e : f.comp (algebraMap (ZMod q) F)=algebraMap (ZMod q) (Closure q) :=
          Subsingleton.elim _ _
        exact DFunLike.congr_fun e z }
  invFun f := f.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl

theorem cardHom :
    Nat.card (F→+*Closure q)=Module.finrank (ZMod q) F := by
  letI : FiniteDimensional (ZMod q) F := inferInstance
  rw [Nat.card_congr (homEquiv (q:=q) F),
    ←Field.finSepDegree_eq_of_isAlgClosed (ZMod q) F (Closure q),
    Field.finSepDegree_eq_finrank_of_isSeparable]

def automorphism : Equiv.Perm (F→+*Closure q) :=
  postPerm (frobeniusEquiv (Closure q) q)

theorem move (n : ℕ) (f : F→+*Closure q) (x : F) :
    (((automorphism (q:=q) F)^n) f) x=(f x)^(q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change ((((automorphism (q:=q) F)^n) f) x)^q=(f x)^(q^(n+1))
    rw [ih,pow_succ,pow_mul]

theorem period (f : F→+*Closure q) :
    let d := Module.finrank (ZMod q) F
    ((automorphism (q:=q) F)^d) f=f ∧
      ∀ k : ℕ,0<k → ((automorphism (q:=q) F)^k) f=f → d≤k := by
  classical
  let d := Module.finrank (ZMod q) F
  letI : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F=q^d := by
    have c := Module.card_eq_pow_finrank (K:=ZMod q) (V:=F)
    rwa [ZMod.card] at c
  refine ⟨?_,?_⟩
  · apply RingHom.ext
    intro x
    rw [move]
    have h := FiniteField.pow_card x
    rw [card] at h
    simpa only [map_pow] using congrArg f h
  · intro k kp fix
    have all (x : F) : x^(q^k)=x := by
      apply f.injective
      rw [map_pow,←move,fix]
    let P : F[X] := X^(q^k)-X
    have p0 : P≠0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F kp.ne' (Fact.out : q.Prime).one_lt
    have mem (x : F) : x∈P.roots := by
      apply (Polynomial.mem_roots p0).mpr
      change (X^(q^k)-X:F[X]).eval x=0
      rw [eval_sub,eval_pow,eval_X,all,sub_self]
    have cover : P.roots.toFinset=Finset.univ := by
      ext x
      simp [mem]
    have le : Fintype.card F≤q^k := by
      have h : Fintype.card F≤Multiset.card P.roots := by
        rw [←Finset.card_univ,←cover]
        exact Multiset.toFinset_card_le _
      exact h.trans (Polynomial.card_roots' P |>.trans
        (FiniteField.X_pow_card_pow_sub_X_natDegree_eq F kp.ne' (Fact.out : q.Prime).one_lt).le)
    rw [card] at le
    exact (Nat.pow_le_pow_iff_right (Fact.out : q.Prime).one_lt).mp le


/-- Every residue-field embedding is reached from any fixed embedding
by a unique Frobenius index below the field degree. -/
theorem orbit_bijective (f : F→+*Closure q) :
    Function.Bijective (fun i : Fin (Module.finrank (ZMod q) F)=>
      ((automorphism (q:=q) F)^i.val) f) := by
  classical
  let g := automorphism (q:=q) F
  letI : Fintype (F→+*Closure q) := @Fintype.ofFinite _ (finiteHom _ _)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    apply Fin.ext
    change (g^i.val) f=(g^j.val) f at h
    rcases le_total i.val j.val with le|le
    · by_contra ne
      have k0 : 0<j.val-i.val := by omega
      have e : (g^i.val) f=(g^i.val) ((g^(j.val-i.val)) f) := by
        rw [←Equiv.Perm.mul_apply,←pow_add,Nat.add_sub_of_le le]
        exact h
      have fixed : (g^(j.val-i.val)) f=f := (Equiv.injective _ e).symm
      have bound := (period (q:=q) F f).2 _ k0 fixed
      omega
    · by_contra ne
      have k0 : 0< i.val-j.val := by omega
      have e : (g^j.val) f=(g^j.val) ((g^(i.val-j.val)) f) := by
        rw [←Equiv.Perm.mul_apply,←pow_add,Nat.add_sub_of_le le]
        exact h.symm
      have fixed : (g^(i.val-j.val)) f=f := (Equiv.injective _ e).symm
      have bound := (period (q:=q) F f).2 _ k0 fixed
      omega
  · rw [Fintype.card_fin,←Nat.card_eq_fintype_card,cardHom (q:=q) F]

end LPPFiniteFieldFrobeniusOrbit

set_option linter.hashCommand false in
#print axioms LPPFiniteFieldFrobeniusOrbit.cardHom
set_option linter.hashCommand false in
#print axioms LPPFiniteFieldFrobeniusOrbit.period

set_option linter.hashCommand false in
#print axioms LPPFiniteFieldFrobeniusOrbit.orbit_bijective
