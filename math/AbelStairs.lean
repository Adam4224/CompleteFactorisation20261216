module

public import AbelKernel
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Astra 6.2. Integrating the actual character summatory function gives
its original absolutely convergent Dirichlet series on Re(s)>1. -/
noncomputable section
namespace AbelStairs
open Finset Complex MeasureTheory Set Filter AbelKernel
open scoped BigOperators Topology Classical LSeries.notation

def stairs (f : ℕ→ℂ) (x : ℝ) := ∑n∈range ⌊x⌋₊, f (n+1)
theorem measurable (f : ℕ→ℂ) : Measurable (stairs f) :=
  (measurable_of_countable (fun k => ∑n∈range k, f (n+1))).comp Nat.measurable_floor

theorem indicatorIntegral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℝ} (hr : 1≤r) (f : ℝ→G) :
    (∫x in Ioi (1:ℝ),(Ici r).indicator f x) = ∫x in Ioi r,f x := by
  rw [setIntegral_indicator measurableSet_Ici]
  rcases hr.eq_or_lt with eq|lt
  · rw [←eq,Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
  · rw [Set.inter_eq_right.mpr (show Set.Ici r⊆Set.Ioi 1 from fun _ hx => lt.trans_le hx),integral_Ici_eq_integral_Ioi]

def atom (f : ℕ→ℂ) (s : ℂ) (n : ℕ) :=
  (Ici ((n+1:ℕ):ℝ)).indicator (fun x : ℝ => (x:ℂ)^(-s-1)*f (n+1))

theorem normAtom (f : ℕ→ℂ) {s : ℂ} (hs : 0<s.re) (n : ℕ) :
    (∫x in Ioi (1:ℝ),‖atom f s n x‖)=‖LSeries.term f s (n+1)‖/s.re := by
  let t : ℝ := n+1
  have ht : 1≤t := by dsimp [t];linarith only [Nat.cast_nonneg (α := ℝ) n]
  have tp : 0<t := zero_lt_one.trans_le ht
  have eq (x : ℝ) : ‖atom f s n x‖=(Ici t).indicator (fun x : ℝ => x^(-s.re-1)*‖f (n+1)‖) x := by
    by_cases h : t≤x
    · have xp := tp.trans_le h
      have hx : x ∈ Ici t := h
      unfold atom
      rw [show ((n+1:ℕ):ℝ) = t by simp [t]]
      rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos xp, sub_re, neg_re, one_re]
    · simp [atom,t,Set.indicator,show ¬(n:ℝ)+1≤x from h]
  simp_rw [eq]
  rw [indicatorIntegral ht,integral_mul_const,integral_Ioi_rpow_of_lt (by linarith only [hs]) tp,
    LSeries.norm_term_eq,if_neg (Nat.succ_ne_zero n)]
  simp only [sub_add_cancel,Real.rpow_neg tp.le,Nat.cast_add,Nat.cast_one]
  change -((t^s.re)⁻¹)/(-s.re)*‖f (n+1)‖=‖f (n+1)‖/t^s.re/s.re
  ring

theorem evalAtom (f : ℕ→ℂ) {s : ℂ} (hs : 0<s.re) (n : ℕ) :
    (∫x in Ioi (1:ℝ),atom f s n x)=LSeries.term f s (n+1)/s := by
  have kn : (-s-1).re < -1 := by simp;linarith only [hs]
  unfold atom
  rw [indicatorIntegral (show 1≤((n+1:ℕ):ℝ) by exact_mod_cast Nat.le_add_left 1 n)]
  rw [integral_mul_const,integral_Ioi_cpow_of_lt kn (by positivity),LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  simp only [sub_add_cancel,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one,Complex.cpow_neg,Nat.cast_succ,Nat.succ_eq_add_one]
  ring

theorem sumAtom (f : ℕ→ℂ) (s : ℂ) {x : ℝ} (hx : 1<x) :
    (∑'n,atom f s n x)=(x:ℂ)^(-s-1)*stairs f x := by
  unfold stairs
  rw [mul_sum,tsum_eq_sum (s := range ⌊x⌋₊)]
  · apply sum_congr rfl;intro n hn
    have a : n+1≤⌊x⌋₊ := mem_range.mp hn
    exact indicator_of_mem (show x∈Ici ((n+1:ℕ):ℝ) from (Nat.le_floor_iff (by linarith : 0≤x)).mp a) _
  · intro n hn
    apply indicator_of_notMem
    intro h
    exact hn (mem_range.mpr ((Nat.le_floor_iff (by linarith : 0≤x)).mpr h))

theorem right (f : ℕ→ℂ) {s : ℂ} (hs : 1<s.re) (conv : LSeriesSummable f s) :
    s*transform (stairs f) s=LSeries f s := by
  have pos := zero_lt_one.trans hs
  have nz : s≠0 := fun h => by simp [h] at pos
  have neg : (-s-1).re < -1 := by simp;linarith only [hs]
  have fi (n) : Integrable (atom f s n) (volume.restrict (Ioi 1)) :=
    ((integrableOn_Ioi_cpow_of_lt neg zero_lt_one).mul_const (f (n+1))).indicator measurableSet_Ici
  have su : Summable (fun n => ∫x in Ioi (1:ℝ),‖atom f s n x‖) := by
    simp_rw [normAtom f pos]
    exact ((summable_nat_add_iff 1).mpr conv.norm).div_const _
  have all := (hasSum_integral_of_summable_integral_norm fi su).tsum_eq
  have pts : (∫x in Ioi (1:ℝ),∑'n,atom f s n x)=transform (stairs f) s :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hx => sumAtom f s hx)
  rw [pts] at all
  simp_rw [evalAtom f pos] at all
  rw [tsum_div_const] at all
  have shift := Summable.tsum_eq_zero_add conv
  simp only [LSeries.term_zero,zero_add] at shift
  rw [←shift] at all
  change LSeries f s/s=transform (stairs f) s at all
  rw [←all];field_simp

end AbelStairs
#print axioms AbelStairs.normAtom
#print axioms AbelStairs.right
