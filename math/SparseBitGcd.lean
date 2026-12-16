module

public import SparseBitField

@[expose] public section

/-! Astra 6.2. Executable reduced Frobenius and binary polynomial gcd
for the field seed test. Euclid stops within the scanned input width. -/
namespace SparseBitGcd
open Polynomial SparseSolverField SparseScalarCodec SparseBitPolynomial SparseBitField
open scoped Polynomial

def degree? : Word→Option ℕ
  | [] => none
  | x::xs =>
    match degree? xs with
    | some d => some (d+1)
    | none => if x=0 then none else some 0

theorem degree_value (a : Word) :
    (degree? a : WithBot ℕ)=(value a).degree := by
  induction a with
  | nil => simp [degree?,value]; rfl
  | cons x xs ih =>
    cases h : degree? xs with
    | none =>
      have hz : (value xs).degree=⊥ := ih.symm.trans h
      have z : value xs=0 := degree_eq_bot.mp hz
      by_cases xz : x=0
      · simp [degree?,h,xz,value,z]; rfl
      · simp only [degree?,h,if_neg xz,value,z,mul_zero,add_zero,degree_C xz]
        rfl
    | some d =>
      have t : (value xs).degree=(d : WithBot ℕ) := ih.symm.trans h
      have mulDeg : (X*value xs).degree=((d+1:ℕ):WithBot ℕ) := by
        rw [degree_mul,degree_X,t,add_comm]; rfl
      have lead : (C x).degree < (X*value xs).degree := by
        rw [mulDeg]
        exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0<d+1))
      simp only [degree?, h, value,degree_add_eq_right_of_degree_lt lead,mulDeg]
      rfl

private theorem monic_binary {p : BPoly} (nz : p≠0) : p.Monic := by
  have h := leadingCoeff_ne_zero.mpr nz
  rw [Monic]
  apply ZMod.val_injective 2
  have lt := ZMod.val_lt p.leadingCoeff
  have nzval : p.leadingCoeff.val≠0 := fun z=>h (ZMod.val_injective 2 (by simpa using z))
  have one : (1:ZMod 2).val=1 := by decide
  omega

def rem (a b : Word) : Word :=
  match degree? b with
  | none => a
  | some d => reduce (b.take (d+1)) d (a.length-d) a

theorem rem_value (a b : Word) : value (rem a b)=value a % value b := by
  cases h : degree? b with
  | none =>
    have hz : (value b).degree=⊥ := (degree_value b).symm.trans h
    simp [rem,h,degree_eq_bot.mp hz]
  | some d =>
    have hb : (value b).degree=(d : WithBot ℕ) := (degree_value b).symm.trans h
    have nz : value b≠0 := by
      intro z
      rw [z,degree_zero] at hb
      cases hb
    have hm := monic_binary nz
    have hd : (value b).natDegree=d := natDegree_eq_of_degree_eq_some hb
    have small : (value a).degree<((d+(a.length-d) : ℕ):WithBot ℕ) :=
      (value_degree a).trans_le (WithBot.coe_le_coe.mpr (show a.length≤d+(a.length-d) by omega))
    let f := b.take (d+1)
    have hf : value f=value b := by
      apply value_take
      rw [hb]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    have equal := reduce_quotient (hf.symm ▸ hm) (hf.symm ▸ hd) (a.length-d) small
    have transfer (p : BPoly) (h : value f=p) :
        AdjoinRoot.mk (value f) (value (reduce f d (a.length-d) a))=
            AdjoinRoot.mk (value f) (value a) →
        AdjoinRoot.mk p (value (reduce f d (a.length-d) a))=AdjoinRoot.mk p (value a) := by
      subst p
      exact id
    have eq := congrArg (AdjoinRoot.modByMonicHom hm) (transfer _ hf equal)
    rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk] at eq
    rw [rem,h,←modByMonic_eq_mod _ hm,←eq]
    symm
    apply (modByMonic_eq_self_iff hm).mpr
    rw [hb]
    exact (value_degree _).trans_le (WithBot.coe_le_coe.mpr (reduce_length _ _ _ _))

def gcdLoop : ℕ→Word→Word→Word
  | 0,_,b => b
  | n+1,a,b => if isZero a then b else gcdLoop n (rem b a) a

def gcd (a b : Word) : Word := gcdLoop a.length a b

theorem gcdLoop_value (n : ℕ) (a b : Word) (fit : (value a).degree<n) :
    value (gcdLoop n a b)=EuclideanDomain.gcd (value a) (value b) := by
  induction n generalizing a b with
  | zero =>
    have z : value a=0 := by
      by_contra nz
      rw [degree_eq_natDegree nz] at fit
      exact (Nat.not_lt_zero _) (WithBot.coe_lt_coe.mp fit)
    simp [gcdLoop,z]
  | succ n ih =>
    by_cases z : value a=0
    · simp [gcdLoop,(isZero_iff _).mpr z,z]
    · have no : isZero a≠true := fun yes=>z ((isZero_iff a).mp yes)
      have lower : (value (rem b a)).degree < (value a).degree := by
        rw [rem_value]
        exact EuclideanDomain.mod_lt _ z
      have cap : (value a).degree≤n := by
        rw [degree_eq_natDegree z] at fit ⊢
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp fit))
      rw [gcdLoop,if_neg no,ih _ _ (lower.trans_le cap),rem_value]
      exact (EuclideanDomain.gcd_val _ _).symm

theorem gcd_value (a b : Word) :
    value (gcd a b)=EuclideanDomain.gcd (value a) (value b) :=
  gcdLoop_value _ _ _ (value_degree a)

def natDegree (a : Word) : ℕ := (degree? a).getD 0

theorem natDegree_value (a : Word) : natDegree a=(value a).natDegree := by
  cases h : degree? a with
  | none =>
    have hz : (value a).degree=⊥ := (degree_value a).symm.trans h
    simp [natDegree,h,degree_eq_bot.mp hz]
  | some d =>
    have hd : (value a).degree=(d : WithBot ℕ) := (degree_value a).symm.trans h
    simp [natDegree,h,natDegree_eq_of_degree_eq_some hd]

end SparseBitGcd
#print axioms SparseBitGcd.gcd_value
