module

public import SparseSequentialBits

@[expose] public section

/-! Astra 6.2. Lists of literal extension-field coefficients. The
coefficient operations are the verified finite binary routines, while
the value is the polynomial used by the recovery proof. -/
namespace SparseRecoveryCodec
open Polynomial SparseSolverField SparseBitPolynomial SparseBitField SparseSequentialBits
open scoped Polynomial

abbrev Code (k : ℕ) := Seed.Bits k
abbrev PolyTape (k : ℕ) := List (Code k)

def oneCode (k : ℕ) : Code k := toBlock [1]

def isZeroCode {k : ℕ} (x : Code k) : Bool := isZero (ofBlock x)

def plus {k : ℕ} : PolyTape k → PolyTape k → PolyTape k
  | [],b => b
  | a,[] => a
  | x::a,y::b => (x+y)::plus a b

def scale {k : ℕ} (f : Word) (x : Code k) (a : PolyTape k) : PolyTape k :=
  a.map (fun y=>prod f x y)

def times {k : ℕ} (f : Word) : PolyTape k → PolyTape k → PolyTape k
  | [],_ => []
  | x::xs,ys => plus (scale f x ys) (0::times f xs ys)

def shift {k : ℕ} (j : ℕ) (a : PolyTape k) : PolyTape k :=
  List.replicate j 0 ++ a

def degree? {k : ℕ} : PolyTape k→Option ℕ
  | [] => none
  | x::xs =>
    match degree? xs with
    | some d => some (d+1)
    | none => if isZeroCode x then none else some 0

def natDegree {k : ℕ} (a : PolyTape k) : ℕ := (degree? a).getD 0

variable {k : ℕ} (s : Seed k)

noncomputable def interpret : PolyTape k→s.Scalar[X]
  | [] => 0
  | x::xs => C (s.codec x)+X*interpret xs

theorem codec_zero : s.codec (0:Code k)=0 :=
  s.basis.equivFun.symm.map_zero

theorem codec_one (pos : 0<k) : s.codec (oneCode k)=1 := by
  rw [oneCode, result_value s _ (by simpa using Nat.succ_le_of_lt pos)]
  simp [value]

theorem codec_add (x y : Code k) : s.codec (x+y)=s.codec x+s.codec y :=
  s.basis.equivFun.symm.map_add x y

theorem codec_neg (x : Code k) : -(s.codec x)=s.codec x := by
  apply (neg_eq_iff_add_eq_zero).mpr
  rw [←codec_add]
  have eq : (x+x:Code k)=0 := by
    funext i
    change x i+x i=0
    rw [←two_mul]
    exact (show (2:ZMod 2)=0 by decide).symm ▸ zero_mul (x i)
  rw [eq,codec_zero]

theorem codec_prod (x y : Code k) : s.codec (prod (seedWord s) x y)=s.codec x*s.codec y :=
  multiply_correct s x y

def inverseCode {k : ℕ} (f : Word) (x : Code k) : Code k :=
  toBlock (inverse f k (ofBlock x))

theorem codec_inverse (pos : 0<k) (x : Code k) :
    s.codec (inverseCode (seedWord s) x)=(s.codec x)⁻¹ :=
  inverse_correct s pos x

theorem zero_iff (x : Code k) : isZeroCode x=true ↔ s.codec x=0 := by
  rw [isZeroCode,isZero_iff,←block_value s x]
  constructor
  · intro z
    rw [z,map_zero]
  · intro z
    have same := congrArg (AdjoinRoot.modByMonicHom s.monic) z
    rw [AdjoinRoot.modByMonicHom_mk,LinearMap.map_zero] at same
    have small : (value (ofBlock x)).degree<s.f.degree := by
      rw [degree_eq_natDegree s.monic.ne_zero,s.exactDegree]
      exact (value_degree _).trans_le (by simp [ofBlock])
    rwa [(modByMonic_eq_self_iff s.monic).mpr small] at same

theorem interpret_plus (a b : PolyTape k) :
    interpret s (plus a b)=interpret s a+interpret s b := by
  induction a generalizing b with
  | nil => simp [plus,interpret]
  | cons x xs ih =>
    cases b with
    | nil => simp [plus,interpret]
    | cons y ys =>
      simp only [plus,interpret,codec_add,map_add,ih,mul_add]
      ring

theorem interpret_scale (x : Code k) (a : PolyTape k) :
    interpret s (scale (seedWord s) x a)=C (s.codec x)*interpret s a := by
  induction a with
  | nil => simp [scale,interpret]
  | cons y ys ih =>
    simp only [scale,List.map_cons,interpret] at ih ⊢
    rw [codec_prod,ih,mul_add,map_mul]
    ring

theorem interpret_times (a b : PolyTape k) :
    interpret s (times (seedWord s) a b)=interpret s a*interpret s b := by
  induction a with
  | nil => simp [times,interpret]
  | cons x xs ih =>
    simp only [times,interpret_plus,interpret_scale,interpret,codec_zero,map_zero,zero_add,ih,add_mul]
    ring

theorem interpret_shift (j : ℕ) (a : PolyTape k) :
    interpret s (shift j a)=X^j*interpret s a := by
  induction j with
  | zero => simp [shift]
  | succ j ih =>
    change interpret s (0::shift j a)=X^(j+1)*interpret s a
    rw [interpret,codec_zero,map_zero,zero_add,ih,pow_succ',mul_assoc]

theorem interpret_neg (a : PolyTape k) : -(interpret s a)=interpret s a := by
  ext i
  induction a generalizing i with
  | nil => simp [interpret]
  | cons x xs ih =>
    cases i with
    | zero => simp [interpret,codec_neg]
    | succ i =>
      have h := ih i
      simp only [coeff_neg] at h
      simp only [coeff_neg,interpret,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,h]

theorem interpret_sub (a b : PolyTape k) :
    interpret s (plus a b)=interpret s a-interpret s b := by
  rw [interpret_plus,sub_eq_add_neg,interpret_neg]

theorem coeff_interpret (a : PolyTape k) (i : ℕ) :
    (interpret s a).coeff i=s.codec (a.getD i 0) := by
  induction a generalizing i with
  | nil => simp [interpret,codec_zero,List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp [interpret,List.getD]
    | succ i => simp [interpret,List.getD_cons_succ,coeff_X_mul,ih]

theorem interpret_degree (a : PolyTape k) : (interpret s a).degree<a.length := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i h
  rw [coeff_interpret,List.getD_eq_default _ _ h,codec_zero]

theorem degree_value (a : PolyTape k) :
    (degree? a : WithBot ℕ)=(interpret s a).degree := by
  induction a with
  | nil => simp [degree?,interpret]; rfl
  | cons x xs ih =>
    cases h : degree? xs with
    | none =>
      have hz : (interpret s xs).degree=⊥ := ih.symm.trans h
      have z : interpret s xs=0 := degree_eq_bot.mp hz
      by_cases xz : isZeroCode x=true
      · simp [degree?,h,xz,interpret,z,(zero_iff s x).mp xz]; rfl
      · simp only [degree?,h,if_neg xz,interpret,z,mul_zero,add_zero,degree_C (fun e=>xz ((zero_iff s x).mpr e))]
        rfl
    | some d =>
      have t : (interpret s xs).degree=(d : WithBot ℕ) := ih.symm.trans h
      have mulDeg : (X*interpret s xs).degree=((d+1:ℕ):WithBot ℕ) := by
        rw [degree_mul,degree_X,t,add_comm]
        rfl
      have lead : (C (s.codec x)).degree < (X*interpret s xs).degree := by
        rw [mulDeg]
        exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0<d+1))
      simp only [degree?, h, interpret,degree_add_eq_right_of_degree_lt lead,mulDeg]
      rfl

theorem natDegree_value (a : PolyTape k) : natDegree a=(interpret s a).natDegree := by
  cases h : degree? a with
  | none =>
    have hz : (interpret s a).degree=⊥ := (degree_value s a).symm.trans h
    simp [natDegree,h,degree_eq_bot.mp hz]
  | some d =>
    have hd : (interpret s a).degree=(d : WithBot ℕ) := (degree_value s a).symm.trans h
    simp [natDegree,h,natDegree_eq_of_degree_eq_some hd]

theorem get_take_lt (a : PolyTape k) (n i : ℕ) (lt : i<n) :
    (a.take n).getD i 0=a.getD i 0 := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons x xs =>
      cases i with
      | zero => rfl
      | succ i => exact ih xs i (by omega)

theorem interpret_take {a : PolyTape k} {n : ℕ} (small : (interpret s a).degree<n) :
    interpret s (a.take n)=interpret s a := by
  ext i
  by_cases lo : i<n
  · rw [coeff_interpret,coeff_interpret,get_take_lt a n i lo]
  · have hi := Nat.le_of_not_lt lo
    have len : (a.take n).length≤ i := (by simp : (a.take n).length≤n).trans hi
    rw [coeff_interpret,List.getD_eq_default _ _ len,codec_zero,
      (degree_lt_iff_coeff_zero _ _).mp small i hi]

end SparseRecoveryCodec
#print axioms SparseRecoveryCodec.interpret_times
#print axioms SparseRecoveryCodec.natDegree_value
