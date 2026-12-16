module

public import KalaiFiniteDraw
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! Astra 6.2. Expected number of random index draws, including
every repetition and the terminal choice. -/
noncomputable section
namespace KalaiWork
open Finset
open scoped BigOperators Classical

def mean (m : ℕ) : ℝ := 1+(_root_.harmonic (m-1):ℝ)
def steps : ℕ→ℕ→ℝ
  | 0,_ => 0
  | t+1,m => 1+(∑j∈Icc 2 m,steps t j)/(m:ℝ)

theorem pos (m : ℕ) : 0≤mean m := by
  unfold mean
  have h : 0≤_root_.harmonic (m-1) := by unfold harmonic;positivity
  positivity

theorem increment (m : ℕ) (mp : 0<m) : mean (m+1)=mean m+1/(m:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
  simp only [mean,Nat.add_sub_cancel,Nat.succ_sub_one,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add_one,one_div]
  ring

theorem first (m : ℕ) (mp : 0<m) : (m:ℝ)*mean m=(m:ℝ)+∑j∈Icc 2 m,mean j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases ez : m=0
    · subst m;simp [mean]
    · have p := Nat.pos_of_ne_zero ez
      have sr := increment m p
      have pm : 0<(m:ℝ) := Nat.cast_pos.mpr p
      have separate : (m:ℝ)*mean (m+1)=(m:ℝ)*mean m+1 := by rw [sr,mul_add,mul_one_div_cancel pm.ne']
      have eq : Icc 2 (m+1)=insert (m+1) (Icc 2 m) := by ext j;simp;omega
      have no : m+1∉Icc 2 m := by simp
      rw [Nat.cast_add_one,eq,sum_insert no]
      nlinarith only [ih p,separate]

theorem truncated (t m : ℕ) (mp : 0<m) : steps t m≤mean m := by
  induction t generalizing m with
  | zero => exact pos m
  | succ t ih =>
    change 1+(∑j∈Icc 2 m,steps t j)/(m:ℝ)≤_
    have z : 0<(m:ℝ) := Nat.cast_pos.mpr mp
    have sum := sum_le_sum (s:=Icc 2 m) (fun j hj => ih j (by have := (mem_Icc.mp hj).1;omega))
    have e := first m mp
    apply (add_le_add_right (div_le_div_of_nonneg_right sum z.le) 1).trans_eq
    field_simp [z.ne']
    nlinarith only [e]

theorem logarithmic (t m : ℕ) (mp : 0<m) : steps t m≤2+Real.log (m:ℝ) := by
  apply (truncated t m mp).trans
  by_cases one : m=1
  · simp [one,mean]
  have p : 0<m-1 := by omega
  have grow := Real.log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr (Nat.sub_le m 1))
  have hb := harmonic_le_one_add_log (m-1)
  change 1+(_root_.harmonic (m-1):ℝ)≤_
  linarith only [grow,hb]

end KalaiWork
#print axioms KalaiWork.logarithmic
