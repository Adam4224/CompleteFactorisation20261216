module

public import SparseRecoveryDivision
public import SparseForwardRecovery

@[expose] public section

/-! Astra 6.2. Execute the stopped Euclidean recovery on literal
extension coefficient words read from the physical scalar stream. -/
namespace SparseRecoveryEuclid
open Polynomial SparseSolverField
open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open SparseRecoveryCodec SparseRecoveryDivision
open scoped Polynomial

def trim {k : ℕ} (a : PolyTape k) : PolyTape k :=
  match degree? a with
  | none => []
  | some d => a.take (d+1)

structure Row (k : ℕ) where
  rem : PolyTape k
  num : PolyTape k
  den : PolyTape k

def update {k : ℕ} (f : Word) (a b : Row k) : Row k :=
  let (q,r) := divide f a.rem b.rem
  ⟨trim r,trim (plus a.num (times f q b.num)),trim (plus a.den (times f q b.den))⟩

def run {k : ℕ} (f : Word) (m : ℕ) : ℕ→Row k→Row k→Option (Row k)
  | 0,_,y => if SparseRecoveryCodec.natDegree y.rem<m then some y else none
  | n+1,x,y => if SparseRecoveryCodec.natDegree y.rem<m then some y else run f m n y (update f x y)

def first (k m : ℕ) : Row k := ⟨shift (2*m) [oneCode k],[oneCode k],[]⟩

def second {k : ℕ} (P : PolyTape k) : Row k := ⟨P,[],[oneCode k]⟩

def normalize {k : ℕ} (f : Word) (a : PolyTape k) : PolyTape k :=
  scale f (inverseCode f (a.getD (SparseRecoveryCodec.natDegree a) 0)) a

def recover {k : ℕ} (f : Word) (m : ℕ) (reads : List (Code k)) : Option (PolyTape k) :=
  (run f m (2*m) (first k m) (second reads.reverse)).map (fun o=>normalize f o.den)

variable {k : ℕ} (s : Seed k)

noncomputable def interpretRow (r : Row k) : SparseForwardEuclid.Row s.Scalar :=
  ⟨interpret s r.rem,interpret s r.num,interpret s r.den⟩

theorem interpret_trim (a : PolyTape k) : interpret s (trim a)=interpret s a := by
  cases h : degree? a with
  | none =>
    have hz : (interpret s a).degree=⊥ := (degree_value s a).symm.trans h
    simp [trim,h,interpret,degree_eq_bot.mp hz]
  | some d =>
    have hd : (interpret s a).degree=(d:WithBot ℕ) := (degree_value s a).symm.trans h
    rw [trim,h]
    apply interpret_take
    rw [hd]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)

theorem trim_width (a : PolyTape k) : (trim a).length≤(interpret s a).natDegree+1 := by
  cases h : degree? a with
  | none => simp [trim,h]
  | some d =>
    have eq := natDegree_value s a
    simp only [SparseRecoveryCodec.natDegree,h,Option.getD_some] at eq
    simp [trim,h,←eq]

theorem interpret_update (pos : 0<k) (a b : Row k) :
    interpretRow s (update (seedWord s) a b)=
      SparseForwardEuclid.step (interpretRow s a) (interpretRow s b) := by
  have eq := divide_correct s pos a.rem b.rem
  dsimp only at eq
  simp only [interpretRow,update,SparseForwardEuclid.step,interpret_trim,interpret_sub,interpret_times,eq.1,eq.2]

theorem interpret_run (pos : 0<k) (m n : ℕ) (a b : Row k) :
    (run (seedWord s) m n a b).map (interpretRow s)=
      SparseForwardEuclid.run m n (interpretRow s a) (interpretRow s b) := by
  induction n generalizing a b with
  | zero =>
    simp only [run, SparseForwardEuclid.run, natDegree_value s b.rem]
    by_cases h : (interpret s b.rem).natDegree < m
    · have h' : (interpretRow s b).rem.natDegree < m := h
      simp only [if_pos h, if_pos h', Option.map_some]
    · have h' : ¬ (interpretRow s b).rem.natDegree < m := h
      simp only [if_neg h, if_neg h', Option.map_none]
  | succ n ih =>
    simp only [run,SparseForwardEuclid.run,natDegree_value s b.rem]
    change (if (interpretRow s b).rem.natDegree<m then some b else
      run (seedWord s) m n b (update (seedWord s) a b)).map (interpretRow s)=_
    split
    · rfl
    · rw [ih,interpret_update s pos]

theorem interpret_first (pos : 0<k) (m : ℕ) :
    interpretRow s (first k m)=SparseForwardEuclid.init₀ m := by
  simp only [interpretRow,first,SparseForwardEuclid.init₀,interpret_shift,interpret,codec_one s pos,map_one,mul_zero,add_zero,mul_one]
  have neg := codec_neg s (oneCode k)
  simp only [codec_one s pos] at neg
  have e : (-(1:s.Scalar[X]))=1 := by
    rw [← C_1,← map_neg,neg]
  rw [e]

theorem interpret_second (pos : 0<k) (P : PolyTape k) :
    interpretRow s (second P)=SparseForwardEuclid.init₁ (interpret s P) := by
  simp [interpretRow,second,SparseForwardEuclid.init₁,interpret,codec_one s pos]

theorem interpret_normalize (pos : 0<k) (a : PolyTape k) :
    interpret s (normalize (seedWord s) a)=
      (interpret s a)*C (interpret s a).leadingCoeff⁻¹ := by
  rw [normalize,interpret_scale,codec_inverse s pos,natDegree_value,←coeff_interpret,←leadingCoeff,mul_comm]

theorem reversed_reads (m : ℕ) (pos : 0<m) (xs : List (Code k)) (len : xs.length=2*m) :
    interpret s xs.reverse=SparseScalarTranscript.reversed m (fun i=>(xs.map s.codec).getD i 0) := by
  ext i
  by_cases short : i<2*m
  · have ii : i<xs.reverse.length := by simpa only [List.length_reverse,len] using short
    have jj : 2*m-1-i<(xs.map s.codec).length := by rw [List.length_map,len]; omega
    rw [coeff_interpret,SparseScalarTranscript.coeff_reversed _ _ short,
      List.getD_eq_getElem _ _ ii, List.getD_eq_getElem _ _ jj,
      List.getElem_map, List.getElem_reverse ii]
    apply congrArg s.codec
    apply congrArg xs.get
    apply Fin.ext
    change xs.length-1-i=2*m-1-i
    rw [len]
  · have big : xs.reverse.length≤ i := by rw [List.length_reverse,len]; omega
    rw [coeff_interpret,List.getD_eq_default _ _ big,codec_zero,
      coeff_eq_zero_of_natDegree_lt ((SparseScalarTranscript.degree_reversed m pos _).trans_le (Nat.le_of_not_lt short))]

theorem literal (pos : 0<k) (m : ℕ) (mp : 0<m) (xs : List (Code k)) (len : xs.length=2*m) :
    (recover (seedWord s) m xs).map (interpret s)=
      SparseForwardRecovery.recover m (fun i=>(xs.map s.codec).getD i 0) := by
  unfold recover SparseForwardRecovery.recover SparseForwardEuclid.search
  rw [←reversed_reads s m mp xs len,←interpret_second s pos,←interpret_first s pos,←interpret_run s pos]
  simp only [Option.map_map,Function.comp_def,interpret_normalize s pos,interpretRow]

end SparseRecoveryEuclid
#print axioms SparseRecoveryEuclid.literal
