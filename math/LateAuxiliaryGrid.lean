module

public import LateAuxiliaryTerminal

@[expose] public section

/-! Astra 6.2. The generated recursion stays on its exact dyadic grid.
The decrement is one full cell even when the child is forced to the base. -/
noncomputable section
namespace LateAuxiliaryGrid
open LateAuxiliarySchedule LateAuxiliaryMargins

set_option maxHeartbeats 4800000
set_option maxRecDepth 10500

def Aligned (j : ℕ) (x : ℝ) : Prop := ∃ k : ℕ, x=(k:ℝ)*grid j

theorem gridReciprocal (j : ℕ) : grid j=1/((2^(5*j):ℕ):ℝ) := by
  rw [grid,epsilon,div_pow,one_pow]
  congr 1
  norm_cast
  rw [←pow_mul,Nat.mul_comm]

theorem baseGrid {j : ℕ} (h : 1≤j) : Aligned j (base j) := by
  let s := 5*j-(3*j+1)
  have mulEq : denominator j*2^s=2^(5*j) := by
    rw [denominator,←pow_add]
    congr 1
    dsimp only [s]
    omega
  have ep : (0:ℝ)<((2^s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have dp : (0:ℝ)<(denominator j:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  refine ⟨baseDigit j*2^s,?_⟩
  rw [gridReciprocal,←mulEq,Nat.cast_mul,Nat.cast_mul]
  unfold base
  field_simp [dp.ne',ep.ne'] <;> ring

theorem sourceGrid (j : ℕ) : Aligned j sourceCut := by
  refine ⟨1024*2^(5*j),?_⟩
  have hp : (0:ℝ)<((2^(5*j):ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [sourceCut,gridReciprocal,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_one_div_cancel hp.ne',mul_one]

theorem roundGrid (j : ℕ) (v : ℝ) : Aligned j (round j v) :=
  ⟨_,rfl⟩

theorem innerGrid {j : ℕ} (h : 1≤j) (P : ℝ) : Aligned j (innerChild j P) := by
  by_cases e : base j≤unc j P
  · change Aligned j (max (base j) (unc j P))
    rw [max_eq_right e]
    exact roundGrid _ _
  · change Aligned j (max (base j) (unc j P))
    rw [max_eq_left (le_of_not_ge e)]
    exact baseGrid h

theorem innerRowsGrid {j : ℕ} (h : 1≤j) (n : ℕ) {P : ℝ} (inGrid : Aligned j P)
    {r : Row} (mem : r∈innerRows j n P) :
    Aligned j r.parent ∧ Aligned j r.width ∧ Aligned j r.child := by
  induction n generalizing P with
  | zero => simp only [innerRows,List.not_mem_nil] at mem
  | succ k ih =>
    rw [innerRows] at mem
    split at mem
    · simp only [List.not_mem_nil] at mem
    · simp only [List.mem_cons] at mem
      rcases mem with e | z
      · rw [e]
        exact ⟨inGrid,roundGrid _ _,innerGrid h P⟩
      · exact ih (innerGrid h P) z

theorem tableGrid {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    Aligned j r.parent ∧ Aligned j r.width ∧ Aligned j r.child := by
  rw [table,List.mem_cons] at mem
  rcases mem with e | z
  · rw [e]
    exact ⟨sourceGrid j,roundGrid _ _,roundGrid _ _⟩
  · exact innerRowsGrid (by omega) _ (roundGrid _ _) z

theorem spacing {j : ℕ} {x y : ℝ} (xg : Aligned j x) (yg : Aligned j y) (lt : x<y) :
    x+grid j≤y := by
  obtain ⟨i,rfl⟩ := xg
  obtain ⟨k,rfl⟩ := yg
  have g0 : 0<grid j := pow_pos (epsilonPos j) _
  have ik : i<k := Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ g0).mp lt)
  have L : (i:ℝ)+1≤k := by exact_mod_cast (Nat.succ_le_of_lt ik)
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right L g0.le

theorem parentGap {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    r.child+grid j≤r.parent := by
  obtain ⟨p,_,t⟩ := tableGrid late mem
  exact spacing t p (LateAuxiliaryRows.all late r mem).drop

private theorem innerRoom {j : ℕ} (late : 12≤j) (n : ℕ) {P : ℝ}
    {r : Row} (mem : r∈innerRows j n P) :
    epsilon j/2≤r.width-r.child := by
  induction n generalizing P with
  | zero => simp only [innerRows,List.not_mem_nil] at mem
  | succ k ih =>
    rw [innerRows] at mem
    split at mem
    · simp only [List.not_mem_nil] at mem
    · rename_i hg
      have G := lt_of_not_ge hg
      simp only [List.mem_cons] at mem
      rcases mem with eq | z
      · rw [eq]
        have wb := (LateAuxiliaryRows.innerWidthBounds late G.le).1
        have tc := LateAuxiliaryRows.contraction late G.le
        have er := epsilonPos j
        have rr := LateAuxiliaryRows.reservePos j
        change (P+(base j+epsilon j)+reserve j)/2≤ innerWidth j P at wb
        change epsilon j/2≤ innerWidth j P-max (base j) (unc j P)
        rcases le_total (base j) (unc j P) with leq | leq
        · rw [max_eq_right leq]
          linarith only [G,wb,tc,er,rr]
        · rw [max_eq_left leq]
          linarith only [G,wb,er,rr]
      · exact ih z

theorem widthGap {j : ℕ} (late : 12≤j) {r : Row} (mem : r∈table j) :
    epsilon j/2≤r.width-r.child := by
  rw [table,List.mem_cons] at mem
  rcases mem with eq | z
  · rw [eq]
    obtain ⟨above,below,_⟩ := LateAuxiliarySource.sourceRange late
    have a := (baseRange late).1
    have e := epsilonPos j
    have rs := LateAuxiliaryRows.reservePos j
    have R : 0<sourceCut := by norm_num [sourceCut]
    have w : (sourceCut+sourceChild j+charge j+reserve j)/2≤sourceWidth j :=
      (roundBounds (by unfold charge;linarith only [a,e,rs,R,above])).1
    change epsilon j/2≤sourceWidth j-sourceChild j
    unfold charge at w
    linarith only [w,below,a,rs]
  · exact innerRoom late _ z

end LateAuxiliaryGrid
#print axioms LateAuxiliaryGrid.parentGap
#print axioms LateAuxiliaryGrid.widthGap
