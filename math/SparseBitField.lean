module

public import SparseBitPolynomial
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Astra 6.2. Executable inverse and literal bit-block conversion for
the selected binary extension. The inverse uses a bounded number of
reduced polynomial multiplications and tests every zero representation. -/
namespace SparseBitField
open Polynomial SparseSolverField SparseScalarCodec SparseBitPolynomial
open scoped Polynomial

def isZero : Word→Bool
  | [] => true
  | a::xs => decide (a=0) && isZero xs

theorem isZero_iff (x : Word) : isZero x=true ↔ value x=0 := by
  induction x with
  | nil => simp [isZero,value]
  | cons x xs ih =>
    simp only [isZero,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨rfl,h⟩
      simp [value,h]
    · intro z
      have z0 := congrArg (fun p : BPoly=>p.coeff 0) z
      have head : x=0 := by simpa [value] using z0
      refine ⟨head,?_⟩
      ext i
      have tail := congrArg (fun p : BPoly=>p.coeff (i+1)) z
      simpa [value,coeff_X_mul] using tail

def power (f : Word) (k : ℕ) (square : Word) : ℕ→Word
  | 0 => [1]
  | i+1 =>
    let prev := power f k square i
    mulMod f k (mulMod f k prev prev) square

def inverse (f : Word) (k : ℕ) (x : Word) : Word :=
  if isZero x then [] else power f k (mulMod f k x x) (k-1)

theorem power_length (f : Word) (k : ℕ) (pos : 0<k) (square : Word) (i : ℕ) :
    (power f k square i).length≤k := by
  cases i with
  | zero => simpa [power] using (Nat.succ_le_of_lt pos)
  | succ i => exact mulMod_length _ _ _ _

theorem inverse_length (f : Word) (k : ℕ) (pos : 0<k) (x : Word) :
    (inverse f k x).length≤k := by
  unfold inverse
  split
  · exact Nat.zero_le _
  · exact power_length _ _ pos _ _

private theorem mulMod_in {f : Word} {p : BPoly} {k : ℕ} (same : value f=p)
    (monic : p.Monic) (deg : p.natDegree=k) (a b : Word) :
    AdjoinRoot.mk p (value (mulMod f k a b))=AdjoinRoot.mk p (value a)*AdjoinRoot.mk p (value b) := by
  subst p
  exact mulMod_quotient monic deg a b

variable {k : ℕ} (s : Seed k)

noncomputable def seedWord : Word := List.ofFn (fun i : Fin (k+1)=>s.f.coeff i.val)

theorem seedWord_value : value (seedWord s)=s.f := by
  ext i
  rw [coeff_value]
  unfold seedWord
  by_cases inside : i<k+1
  · have before : i<(List.ofFn (fun i : Fin (k+1)=>s.f.coeff i.val)).length := by
      simpa only [List.length_ofFn] using inside
    rw [List.getD_eq_get _ _ ⟨_,before⟩,List.get_ofFn]
    rfl
  · have outside : (List.ofFn (fun i : Fin (k+1)=>s.f.coeff i.val)).length≤ i := by
      simpa only [List.length_ofFn] using Nat.le_of_not_gt inside
    rw [List.getD_eq_default _ _ outside]
    exact (coeff_eq_zero_of_natDegree_lt (by rw [s.exactDegree]; omega)).symm

def ofBlock (a : Seed.Bits k) : Word := List.ofFn a

def toBlock (x : Word) : Seed.Bits k := fun i=>x.getD i.val 0

theorem block_left (x : Word) (fit : x.length≤k) : fromBits (toBlock (k:=k) x)=value x := by
  ext i
  by_cases inside : i<k
  · exact (fromBits_coeff (toBlock (k:=k) x) ⟨i,inside⟩).trans (coeff_value x i).symm
  · have late : k≤ i := Nat.le_of_not_lt inside
    rw [(degree_lt_iff_coeff_zero _ _).mp (fromBits_small _) i late,
      coeff_value,List.getD_eq_default _ _ (fit.trans late)]

theorem block_right (a : Seed.Bits k) : toBlock (ofBlock a)=a := by
  funext i
  change (List.ofFn a).getD i.val 0=a i
  have inside : i.val<(List.ofFn a).length := by rw [List.length_ofFn]; exact i.isLt
  rw [List.getD_eq_get _ _ ⟨_,inside⟩,List.get_ofFn]
  rfl

theorem block_value (a : Seed.Bits k) :
    AdjoinRoot.mk s.f (value (ofBlock a))=s.codec a := by
  rw [←block_left (k:=k) (ofBlock a) (by simp [ofBlock]),block_right,quotient_fromBits]

theorem result_value (x : Word) (fit : x.length≤k) :
    s.codec (toBlock x)=AdjoinRoot.mk s.f (value x) := by
  rw [←quotient_fromBits,block_left x fit]

theorem multiply_value (a b : Word) :
    AdjoinRoot.mk s.f (value (mulMod (seedWord s) k a b)) =
      AdjoinRoot.mk s.f (value a)*AdjoinRoot.mk s.f (value b) :=
  mulMod_in (seedWord_value s) s.monic s.exactDegree a b

theorem add_correct (a b : Seed.Bits k) :
    s.codec (toBlock (add (ofBlock a) (ofBlock b))) = s.codec a+s.codec b := by
  rw [result_value s _ (by simp [length_add,ofBlock]),value_add,map_add,block_value,block_value]

theorem multiply_correct (a b : Seed.Bits k) :
    s.codec (toBlock (mulMod (seedWord s) k (ofBlock a) (ofBlock b)))=s.codec a*s.codec b := by
  rw [result_value s _ (mulMod_length _ _ _ _),multiply_value,block_value,block_value]

theorem power_value (x : Word) (i : ℕ) :
    AdjoinRoot.mk s.f (value (power (seedWord s) k (mulMod (seedWord s) k x x) i)) =
      (AdjoinRoot.mk s.f (value x))^(2^(i+1)-2) := by
  induction i with
  | zero => norm_num [power,value]
  | succ i ih =>
    simp only [power,multiply_value,ih]
    rw [←pow_two (AdjoinRoot.mk s.f (value x)), ←pow_two ((AdjoinRoot.mk s.f (value x))^(2^(i+1)-2)),
      ←pow_mul,←pow_add]
    congr 1
    rw [pow_succ 2 (i+1)]
    have pos : 1≤2^i := Nat.one_le_pow _ _ (by decide : 0<2)
    rw [pow_succ 2 i]
    omega

theorem inverse_correct (pos : 0<k) (a : Seed.Bits k) :
    s.codec (toBlock (inverse (seedWord s) k (ofBlock a)))=(s.codec a)⁻¹ := by
  rw [result_value s _ (inverse_length _ _ pos _)]
  unfold inverse
  by_cases is : isZero (ofBlock a)=true
  · rw [if_pos is,value,map_zero,←block_value s a,(isZero_iff _).mp is,map_zero,inv_zero]
  · rw [if_neg is,power_value,block_value,Nat.sub_add_cancel (by omega : 1≤k)]
    have nz : s.codec a≠0 := by
      intro z
      apply is
      apply (isZero_iff _).mpr
      have e := result_value s (ofBlock a) (by simp [ofBlock])
      rw [block_right] at e
      have val := congrArg (AdjoinRoot.modByMonicHom s.monic) (e.symm.trans z)
      rw [AdjoinRoot.modByMonicHom_mk, LinearMap.map_zero] at val
      have small : (value (ofBlock a)).degree<s.f.degree := by
        rw [degree_eq_natDegree s.monic.ne_zero,s.exactDegree]
        exact (value_degree (ofBlock a)).trans_le (by simp [ofBlock])
      rwa [(modByMonic_eq_self_iff s.monic).mpr small] at val
    have order : (s.codec a)^(2^k-1)=1 := by
      have h := FiniteField.pow_card_sub_one_eq_one (s.codec a) nz
      rwa [Seed.cardinality] at h
    have p2 : 2≤2^k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [pow_succ]
      have one : 1≤2^j := Nat.one_le_pow _ _ (by decide : 0<2)
      omega
    calc
      (s.codec a)^(2^k-2) = ((s.codec a)^(2^k-2)*s.codec a)*(s.codec a)⁻¹ := by
        rw [mul_assoc,mul_inv_cancel₀ nz,mul_one]
      _ = (s.codec a)⁻¹ := by
        rw [←pow_succ,show 2^k-2+1=2^k-1 by omega,order,one_mul]

end SparseBitField
#print axioms SparseBitField.add_correct
#print axioms SparseBitField.multiply_correct
#print axioms SparseBitField.inverse_correct
