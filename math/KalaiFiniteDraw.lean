module

public import KalaiProductLaw
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Astra 6.2. Truncated execution of the monotone chain, convergence
to the exact prime-product law, and the mass after the acceptance coin. -/
noncomputable section
namespace KalaiFiniteDraw
open Finset Filter KalaiProductLaw
open scoped Classical BigOperators Topology

def branchWith (F : ℕ→ℕ→ℝ) (j b : ℕ) := if j.Prime then if j∣b then F j (b/j) else 0 else F j b

def run : ℕ→ℕ→ℕ→ℝ
  | 0,_,_ => 0
  | t+1,m,b => ((if b=1 then (1:ℝ) else 0)+∑j∈Icc 2 m,branchWith (run t) j b)/m

theorem error (M : ℕ) (Mp : 0<M) (t m b : ℕ) (mp : 0<m) (mm : m≤M) (bp : 0<b) :
    |run t m b-mass m b|≤(1-1/(M:ℝ))^t := by
  have mr : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have inv1 : 1/(M:ℝ)≤1 := (div_le_one mr).mpr (by exact_mod_cast Mp)
  have nonneg := sub_nonneg.mpr inv1
  induction t generalizing m b with
  | zero => simpa [run,abs_of_nonneg (bounds m b bp).1] using (bounds m b bp).2
  | succ t ih =>
    let q := (1-1/(M:ℝ))^t
    have qz : 0≤q := pow_nonneg nonneg _
    have xp : 0<(m:ℝ) := Nat.cast_pos.mpr mp
    have branchE (j) (hj : j∈Icc 2 m) : |branchWith (run t) j b-branch j b|≤q := by
      obtain ⟨jl,ju⟩ := mem_Icc.mp hj
      have jp : 0<j := by omega
      have jM := ju.trans mm
      dsimp only [branchWith,branch]
      split_ifs with pr dv
      · exact ih j (b/j) jp jM (Nat.div_pos (Nat.le_of_dvd bp dv) jp)
      · simpa using qz
      · exact ih j b jp jM bp
    have sum := (abs_sum_le_sum_abs (fun j => branchWith (run t) j b-branch j b) (Icc 2 m)).trans (sum_le_sum branchE)
    have full := firstDraw m b mp bp
    have val : mass m b=((if b=1 then (1:ℝ) else 0)+∑j∈Icc 2 m,branch j b)/m :=
      (eq_div_iff xp.ne').mpr ((mul_comm _ _).trans full)
    rw [run,val,←sub_div,abs_div,abs_of_pos xp]
    rw [show (if b=1 then (1:ℝ) else 0)+(∑j∈Icc 2 m,branchWith (run t) j b)-
          ((if b=1 then (1:ℝ) else 0)+∑j∈Icc 2 m,branch j b)=
          ∑j∈Icc 2 m,(branchWith (run t) j b-branch j b) by rw [sum_sub_distrib];ring]
    have card : ((Icc 2 m).card:ℝ)=(m:ℝ)-1 := by
      rw [Nat.card_Icc,show m+1-2=m-1 by omega,Nat.cast_sub mp,Nat.cast_one]
    rw [sum_const,nsmul_eq_mul,card] at sum
    apply (div_le_div_of_nonneg_right sum xp.le).trans
    rw [pow_succ]
    have i := one_div_le_one_div_of_le xp (Nat.cast_le.mpr mm)
    have eq : (((m:ℝ)-1)*q)/m=q*(1-1/m) := by field_simp [xp.ne']
    rw [eq];exact mul_le_mul_of_nonneg_left (sub_le_sub_left i 1) qz

theorem converges (M b : ℕ) (mp : 0<M) (bp : 0<b) : Tendsto (fun t => run t M b) atTop (𝓝 (mass M b)) := by
  have mr : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  have l : 0≤1-1/(M:ℝ) := sub_nonneg.mpr ((div_le_one mr).mpr (by exact_mod_cast mp))
  have u : 1-1/(M:ℝ)<1 := sub_lt_self _ (one_div_pos.mpr mr)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one l u
  apply Metric.tendsto_atTop.mpr
  intro δ dp
  obtain ⟨t,ht⟩ := Metric.tendsto_atTop.mp lim δ dp
  refine ⟨t,fun v hv => ?_⟩
  rw [Real.dist_eq]
  apply (error M mp v M b mp le_rfl bp).trans_lt
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg l v)] using ht v hv

theorem thinned (M b : ℕ) (bp : 0<b) (keep : b≤M) :
    Tendsto (fun t => run t M b*((b:ℝ)/M)) atTop (𝓝 (constant M/M)) := by
  have mp := bp.trans_le keep
  have fit : fits M b := fun p _ dv => (Nat.le_of_dvd bp dv).trans keep
  have lim := (converges M b mp bp).mul_const ((b:ℝ)/M)
  have eq : mass M b*((b:ℝ)/M)=constant M/M := by
    rw [mass,if_pos fit];field_simp [(Nat.cast_pos.mpr bp : 0<(b:ℝ)).ne',(Nat.cast_pos.mpr mp : 0<(M:ℝ)).ne']
  rwa [eq] at lim

end KalaiFiniteDraw
#print axioms KalaiFiniteDraw.converges
#print axioms KalaiFiniteDraw.thinned
