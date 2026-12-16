module

public import TotientLoss
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Astra 6.2. The exact candidate mass for Kalai's monotone
factored-integer draw. The recursion includes repeated visits. -/
noncomputable section
namespace KalaiProductLaw
open Finset
open scoped BigOperators Classical

def fits (m b : ℕ) : Prop := ∀p,p.Prime → p∣b → p≤m
instance (m b : ℕ) : Decidable (fits m b) := Classical.propDecidable _

def constant : ℕ→ℝ
  | 0 => 1
  | m+1 => if (m+1).Prime then constant m*(1-1/((m:ℝ)+1)) else constant m

def mass (m b : ℕ) : ℝ := if fits m b then constant m/(b:ℝ) else 0
def branch (j b : ℕ) : ℝ := if j.Prime then if j∣b then mass j (b/j) else 0 else mass j b

theorem constantBounds (m : ℕ) : 0<constant m ∧ constant m≤1 := by
  induction m with
  | zero => norm_num [constant]
  | succ m ih =>
    rw [constant]
    split_ifs with pr
    · have two : (2:ℝ)≤(m:ℝ)+1 := by exact_mod_cast pr.two_le
      have x : 0<(m:ℝ)+1 := by positivity
      have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) two
      exact ⟨mul_pos ih.1 (by linarith only [u]),(mul_le_of_le_one_right ih.1.le (sub_le_self _ (one_div_nonneg.mpr x.le))).trans ih.2⟩
    · exact ih

theorem bounds (m b : ℕ) (bp : 0<b) : 0≤mass m b ∧ mass m b≤1 := by
  unfold mass;split
  · exact ⟨div_nonneg (constantBounds m).1.le (Nat.cast_nonneg b),
      (div_le_one (Nat.cast_pos.mpr bp)).mpr ((constantBounds m).2.trans (by exact_mod_cast bp : (1:ℝ)≤b))⟩
  · norm_num

theorem stepFit (m b : ℕ) (skip : ¬(m+1).Prime ∨ ¬m+1∣b) : fits (m+1) b ↔ fits m b := by
  constructor
  · intro h p pp db
    have ub := h p pp db
    have ne : p≠m+1 := by rintro rfl;exact skip.elim (fun no => no pp) (fun no => no db)
    omega
  · exact fun h p pp db => (h p pp db).trans (Nat.le_succ _)

theorem divided (j b : ℕ) (jp : j.Prime) (dv : j∣b) : fits j (b/j) ↔ fits j b := by
  have eq := Nat.div_mul_cancel dv
  constructor
  · intro h p pp db
    rw [←eq] at db
    rcases pp.dvd_mul.mp db with l|r
    · exact h p pp l
    · exact (Nat.dvd_prime jp).mp r |>.elim (fun v => (pp.ne_one v).elim) (fun v => v.le)
  · exact fun h p pp db => h p pp (db.trans (Nat.div_dvd_of_dvd dv))

theorem initial (b : ℕ) (_bp : 0<b) : mass 1 b=if b=1 then 1 else 0 := by
  by_cases eq : b=1
  · have fit : fits 1 1 := fun p pp db => (pp.ne_one (Nat.dvd_one.mp db)).elim
    simp [eq,mass,fit,constant,Nat.not_prime_one]
  · obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd eq
    have bad : ¬fits 1 b := fun h => (not_le.mpr pp.one_lt) (h p pp dv)
    simp [mass,bad,eq]

theorem adjacent (m b : ℕ) (bp : 0<b) : ((m:ℝ)+1)*mass (m+1) b=(m:ℝ)*mass m b+branch (m+1) b := by
  have op : 0<(m:ℝ)+1 := by positivity
  have br : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  by_cases pr : (m+1).Prime
  · by_cases dv : m+1∣b
    · have old : ¬fits m b := fun h => (Nat.not_succ_le_self m) (h _ pr dv)
      have part := divided (m+1) b pr dv
      have cd : 0<b/(m+1) := Nat.div_pos (Nat.le_of_dvd bp dv) (Nat.succ_pos _)
      by_cases ok : fits (m+1) b
      · have cut := part.mpr ok
        simp only [branch,if_pos pr,if_pos dv,mass,if_pos ok,if_pos cut,if_neg old,mul_zero,zero_add]
        apply (eq_div_iff (Nat.cast_pos.mpr cd : 0<((b/(m+1):ℕ):ℝ)).ne').mpr
        field_simp [br.ne']
        have castDiv : ((m : ℝ) + 1) * (↑(b / (m + 1)) : ℝ) = (b : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' dv
        linear_combination constant (m + 1) * castDiv
      · simp [mass,branch,pr,dv,old,ok,mt part.mp ok]
    · have fit := stepFit m b (Or.inr dv)
      by_cases hh : fits m b
      · have there := fit.mpr hh
        simp only [branch,if_pos pr,if_neg dv,mass,if_pos hh,if_pos there,add_zero,constant]
        field_simp [op.ne',br.ne'];ring
      · simp [mass,branch,pr,dv,hh,mt fit.mp hh]
  · have fit := stepFit m b (Or.inl pr)
    have same : mass (m+1) b=mass m b := by unfold mass;rw [if_congr fit rfl rfl,constant,if_neg pr]
    rw [branch,if_neg pr,same];ring

theorem firstDraw (m b : ℕ) (mp : 0<m) (bp : 0<b) :
    (m:ℝ)*mass m b=(if b=1 then (1:ℝ) else 0)+∑j∈Icc 2 m,branch j b := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases m0 : m=0
    · subst m;simp [initial b bp]
    · have pm := Nat.pos_of_ne_zero m0
      have set : Icc 2 (m+1)=insert (m+1) (Icc 2 m) := by ext t;simp;omega
      have no : m+1∉Icc 2 m := by simp
      rw [Nat.cast_add_one,adjacent _ _ bp,ih pm,set,sum_insert no];ring
end KalaiProductLaw
#print axioms KalaiProductLaw.adjacent
#print axioms KalaiProductLaw.firstDraw
