module

public import LateAuxiliaryRows

@[expose] public section

/-! Astra 6.2. The exact finite allocator reaches the common terminal
cutoff before exhausting its printed fuel for each late index. -/
noncomputable section
namespace LateAuxiliaryTerminal
open LateAuxiliarySchedule LateAuxiliaryMargins LateAuxiliaryRows

set_option maxHeartbeats 3700000
set_option maxRecDepth 10000

theorem depthBound {j : ℕ} (late : 12≤j) {P : ℝ} (base_le : base j≤P)
    (n fuel : ℕ) (steps : n+1≤fuel)
    (above : P-base j≤(3:ℝ)^n*(3*epsilon j/2)) :
    P=base j ∨ ∃ row∈innerRows j fuel P, row.child=base j := by
  induction n generalizing P fuel with
  | zero =>
    by_cases z : P=base j
    · exact Or.inl z
    right
    have G := lt_of_le_of_ne base_le (Ne.symm z)
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
    have H := contraction late base_le
    have K : unc j P≤base j := by
      rw [pow_zero,one_mul] at above
      linarith only [H,above]
    have clamp : innerChild j P=base j := max_eq_left K
    refine ⟨⟨P,innerWidth j P,innerChild j P,false⟩,?_,clamp⟩
    rw [innerRows,if_neg (not_le.mpr G)]
    exact List.mem_cons_self ..
  | succ n ih =>
    by_cases z : P=base j
    · exact Or.inl z
    right
    have G := lt_of_le_of_ne base_le (Ne.symm z)
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
    let t := innerChild j P
    have first : ∀ x : Row, x∈innerRows j f t →
        x∈innerRows j (f+1) P := by
      intro x hx
      rw [innerRows,if_neg (not_le.mpr G)]
      exact List.mem_cons_of_mem _ hx
    by_cases c : t=base j
    · refine ⟨⟨P,innerWidth j P,t,false⟩,?_,c⟩
      rw [innerRows,if_neg (not_le.mpr G)]
      exact List.mem_cons_self ..
    have lt : base j<t := lt_of_le_of_ne (le_max_left _ _) (Ne.symm c)
    have ul : base j<unc j P := by
      by_contra! h
      exact c (max_eq_left h)
    have eq : t=unc j P := max_eq_right ul.le
    have H := contraction late base_le
    have ep := epsilonPos j
    have a2 : t-base j≤(3:ℝ)^n*(3*epsilon j/2) := by
      rw [eq]
      rw [pow_succ] at above
      linarith only [H,above,ep]
    have out := ih (le_max_left (base j) (unc j P)) f (by omega) a2
    rcases out with h | ⟨x,hx,e⟩
    · exact False.elim (c h)
    · exact ⟨x,first x hx,e⟩

theorem terminal {j : ℕ} (late : 12≤j) :
    ∃ row∈table j, row.source=false ∧ row.child=base j ∧
      ∀ N : ℕ, childAt j row N=baseCut j N := by
  have m := LateAuxiliarySource.sourceRange late
  have p2 : (0:ℝ)<((2^j:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q : ((2^j:ℕ):ℝ)≤(3:ℝ)^j := by
    exact_mod_cast (pow_le_pow_left₀ (by decide : (0:ℕ)≤2) (by decide : (2:ℕ)≤3) j)
  have q' : (1:ℝ)≤(3:ℝ)^j*epsilon j := by
    unfold epsilon
    rw [mul_one_div]
    exact (one_le_div p2).mpr q
  have ready : sourceChild j-base j≤(3:ℝ)^(j+6)*(3*epsilon j/2) := by
    have b0 := (baseRange late).1
    have u : sourceChild j<1024 := m.2.1
    rw [pow_add]
    have eq : (3:ℝ)^j*(3:ℝ)^6*(3*epsilon j/2)=(2187/2)*((3:ℝ)^j*epsilon j) := by ring
    rw [eq]
    have z := mul_le_mul_of_nonneg_left q' (by norm_num : (0:ℝ)≤2187/2)
    linarith only [z,u,b0]
  have enough : (j+6)+1≤(j+1)^2-1 := by
    have a : j+8≤(j+1)^2 := by nlinarith only [late,Nat.zero_le (j^2)]
    omega
  have hit := depthBound late m.1.le (j+6) ((j+1)^2-1) enough ready
  obtain ⟨r,mem,cut⟩ := hit.resolve_left m.1.ne'
  have localOnly : ∀ f P r, r∈innerRows j f P → r.source=false := by
    intro f
    induction f with
    | zero => simp [innerRows]
    | succ k ih =>
      intro P z hz
      rw [innerRows] at hz
      split at hz
      · simp at hz
      · simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · rfl
        · exact ih _ _ hz
  exact ⟨r,List.mem_cons_of_mem _ mem,localOnly _ _ _ mem,cut,fun N=>by simp [childAt,cut]⟩

end LateAuxiliaryTerminal
#print axioms LateAuxiliaryTerminal.depthBound
#print axioms LateAuxiliaryTerminal.terminal
