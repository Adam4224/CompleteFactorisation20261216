module

public import NativeWeightedRoutedRooted

@[expose] public section

/-! Astra 6.2. Exact finite error combination for physical routed observations. -/
noncomputable section
namespace NativeJointRoutedBound
open Finset Real FifthIncoming
open NativeWeightedPooledCentre (primeBias)
open scoped Classical BigOperators

/-- The deterministic radius approximation keeps each point's own denominator. -/
theorem sumRelative {ι : Type*} (S : Finset ι) (u v : ι→ℝ) (ε : ℝ)
    (h : ∀i∈S,|u i-v i|≤ε*v i) :
    |(∑i∈S,u i)-(∑i∈S,v i)| ≤ ε*(∑i∈S,v i) := by
  rw [←sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

theorem bias {M Q : ℕ} (m : 32≤M) (hQ : Q∈fieldPrimes M) :
    1≤primeBias M Q ∧ primeBias M Q≤2 := by
  have h := fieldPrimeData hQ
  have vp : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h.1.pos)
  have a : Q.totient≤M := (Nat.totient_le Q).trans h.2.2
  have b : M≤2*Q.totient := by
    rw [Nat.totient_prime h.1]
    omega
  refine ⟨(le_div_iff₀ vp).mpr ?_,(div_le_iff₀ vp).mpr ?_⟩
  · rw [one_mul]
    exact_mod_cast a
  · exact_mod_cast b

def bad (c x : ℝ) : ℝ := if c/10 < |x| then 1 else 0

def resFail (c R : ℝ) : ℝ := if c/128 < |R| then 1 else 0

theorem squareBound {c R : ℝ} (p : 0<c) :
    resFail c R≤(16384/c^2)*R^2 := by
  unfold resFail
  split
  · rename_i far
    have q := pow_le_pow_left₀ (div_nonneg p.le (by norm_num : (0:ℝ)≤128)) far.le 2
    rw [sq_abs,div_pow] at q
    have u := (div_le_iff₀ (show (0:ℝ)<128^2 by norm_num)).mp q
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos p)).mpr
    simpa only [one_mul,show (128:ℝ)^2=16384 by norm_num,mul_comm (R^2)] using u
  · positivity

theorem combine {c a W S U R Z : ℝ} (c0 : 0≤c) (a2 : a≤2) (decode : Z=U+R)
    (geometry : |S-W|≤W/256) :
    bad c (Z-c*a) ≤ (if c/20 < |W-c*a| then (1:ℝ) else 0)+
      (if S/64 < |U-S| then (1:ℝ) else 0)+resFail c R := by
  unfold bad resFail
  by_cases obs : c/10 < |Z-c*a|
  · rw [if_pos obs]
    by_cases w : c/20 < |W-c*a|
    · rw [if_pos w]
      split <;> split <;> norm_num
    by_cases u : S/64 < |U-S|
    · rw [if_neg w,if_pos u]
      split <;> norm_num
    by_cases r : c/128 < |R|
    · simp only [if_neg w,if_neg u,if_pos r,zero_add,le_refl]
    have wb := le_of_not_gt w
    have ub := le_of_not_gt u
    have rb := le_of_not_gt r
    have hh : W≤(41/20:ℝ)*c := by
      have x := (le_abs_self (W-c*a)).trans wb
      have y := mul_le_mul_of_nonneg_left a2 c0
      linarith only [x,y]
    have hs : S≤(257/256:ℝ)*W := by
      have x := (le_abs_self (S-W)).trans geometry
      linarith only [x]
    have tri : |Z-c*a|≤|R|+|U-S|+|S-W|+|W-c*a| := by
      rw [show Z-c*a=((R+(U-S))+(S-W))+(W-c*a) by rw [decode];ring]
      exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    have sg : |S-W|≤((41/20:ℝ)*c)/256 := geometry.trans (div_le_div_of_nonneg_right hh (by norm_num))
    have ss : S≤((257/256:ℝ)*(41/20))*c := hs.trans
      ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by ring))
    have uu : |U-S|≤(((257/256:ℝ)*(41/20))*c)/64 :=
      ub.trans (div_le_div_of_nonneg_right ss (by norm_num))
    have total := tri.trans (add_le_add (add_le_add (add_le_add rb uu) sg) wb)
    have num : (1/128:ℝ)+((257/256)*(41/20))/64+(41/20)/256+1/20≤1/10 := by norm_num
    have cap := mul_le_mul_of_nonneg_right num c0
    have e : c/128+((257/256:ℝ)*(41/20)*c)/64+((41/20:ℝ)*c)/256+c/20≤c/10 := by
      convert cap using 1 <;> ring
    exact (not_le_of_gt obs (total.trans e)).elim
  · rw [if_neg obs]
    split <;> split <;> split <;> norm_num

end NativeJointRoutedBound
