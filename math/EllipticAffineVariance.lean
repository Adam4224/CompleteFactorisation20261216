module

public import FastEllipticWeightedSource

@[expose] public section

/-! Astra 6.2. First and second affine point moments over the original
short Weierstrass coefficient pairs, including singular pairs. -/
noncomputable section
namespace EllipticAffineVariance
open Finset FastEllipticModelFibres GuardedEllipticArithmetic
open scoped Classical BigOperators
variable {q : ℕ} [Fact q.Prime]
abbrev K (q : ℕ) := ZMod q
abbrev Pair (q : ℕ) := K q × K q

def intercept (a : K q) (s : Pair q) := s.2^2-s.1^3-a*s.1
def inc (ab s : Pair q) : ℝ := if ab.2=intercept ab.1 s then 1 else 0
def count (ab : Pair q) := ∑s : Pair q,inc ab s

theorem model (ab : Pair q) :
    count ab=(Nat.card (AffineLocus (model ab.1 ab.2)):ℝ) := by
  classical
  let E : Pair q→Prop := fun z=>(GuardedEllipticArithmetic.model ab.1 ab.2).toAffine.Equation z.1 z.2
  letI : Fintype (AffineLocus (GuardedEllipticArithmetic.model ab.1 ab.2)) := Fintype.ofFinite _
  change _=(Nat.card {z : Pair q // E z}:ℝ)
  rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype (univ.filter E) (fun z=>by simp),card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro s _
  have agree : ab.2=intercept ab.1 s ↔ E s := by
    rw [show E s ↔ _ from modelEquation ab.1 ab.2 s.1 s.2]
    unfold intercept;constructor <;> intro h <;> linear_combination -h
  by_cases h : E s
  · have hit : (GuardedEllipticArithmetic.model ab.1 ab.2).toAffine.Equation s.1 s.2 := h
    unfold inc
    rw [if_pos (agree.mpr h),if_pos hit,Nat.cast_one]
  · have miss : ¬(GuardedEllipticArithmetic.model ab.1 ab.2).toAffine.Equation s.1 s.2 := h
    unfold inc
    rw [if_neg (mt agree.mp h),if_neg miss,Nat.cast_zero]

theorem at_one (s : Pair q) : ∑ab : Pair q,inc ab s=(q:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp [inc,ZMod.card]

theorem first : ∑ab : Pair q,count ab=(q:ℝ)^3 := by
  unfold count;rw [sum_comm];simp only [at_one,sum_const,card_univ,Fintype.card_prod,ZMod.card,
    nsmul_eq_mul,Nat.cast_mul];ring

theorem at_two (s t : Pair q) :
    ∑ab : Pair q,inc ab s*inc ab t =
      if s.1=t.1 then (if s.2^2=t.2^2 then (q:ℝ) else 0) else 1 := by
  rw [Fintype.sum_prod_type]
  have inner (a : K q) : ∑b : K q,inc (a,b) s*inc (a,b) t=
      if intercept a s=intercept a t then (1:ℝ) else 0 := by
    rw [sum_eq_single (intercept a s)]
    · simp [inc]
    · intro b _ ne;simp [inc,ne]
    · simp
  simp_rw [inner]
  by_cases xs : s.1=t.1
  · rw [if_pos xs]
    have agree (a : K q) : intercept a s=intercept a t ↔ s.2^2=t.2^2 := by
      simp [intercept,xs]
    simp only [agree,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    split <;> ring
  · rw [if_neg xs]
    let A:=(s.2^2-s.1^3-(t.2^2-t.1^3))/(s.1-t.1)
    have agree (a : K q) : intercept a s=intercept a t ↔ a=A := by
      rw [show (a=A) ↔ _ from eq_div_iff (sub_ne_zero.mpr xs)]
      unfold intercept;constructor <;> intro h <;> linear_combination -h
    simp [agree]

theorem energy_as_pairs :
    ∑ab : Pair q,(count ab)^2 = ∑s : Pair q,∑t : Pair q,∑ab : Pair q,inc ab s*inc ab t := by
  simp only [count,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro s _
  rw [sum_comm];apply sum_congr rfl;intro t _
  apply sum_congr rfl;intro ab _;ring

theorem same_ordinate (odd : (2:K q)≠0) (y : K q) :
    ∑v : K q,(if y^2=v^2 then (1:ℝ) else 0)=if y=0 then 1 else 2 := by
  by_cases yz : y=0
  · subst y
    have hh (v : K q) : (0:K q)^2=v^2 ↔ v=0 := by simp [eq_comm, sq_eq_zero_iff]
    simp only [hh,sum_ite_eq',mem_univ,if_true]
  · have distinct : y≠ -y := by
      intro eq
      have a : 2*y=0 := by linear_combination eq
      exact (mul_ne_zero odd yz) a
    have terms (v : K q) : (if y^2=v^2 then (1:ℝ) else 0) =
        (if v=y then 1 else 0)+(if v= -y then 1 else 0) := by
      have h : y^2=v^2 ↔ v=y ∨ v= -y := by
        rw [sq_eq_sq_iff_eq_or_eq_neg]
        constructor
        · rintro (hv|hv)
          · exact Or.inl hv.symm
          · exact Or.inr (by rw [hv,neg_neg])
        · rintro (hv|hv)
          · exact Or.inl hv.symm
          · exact Or.inr (by rw [hv,neg_neg])
      by_cases hy : v=y <;> by_cases hn : v= -y <;> simp_all
    simp_rw [terms];simp [yz,sum_add_distrib];norm_num

private theorem sum_single_change (a : K q) (z w : ℝ) :
    ∑v : K q,(if a=v then z else w)=(q:ℝ)*w+(z-w) := by
  have diff (v : K q) : (if a=v then z else w)=w+(if a=v then z-w else 0) := by
    split <;> simp_all
  simp [diff,sum_add_distrib,ZMod.card]

theorem row_moment (odd : (2:K q)≠0) (s : Pair q) :
    ∑t : Pair q,∑ab : Pair q,inc ab s*inc ab t =
      (q:ℝ)^2+(if s.2=0 then 0 else (q:ℝ)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [at_two]
  have inner (z : K q) : ∑v : K q,(if s.1=z then (if s.2^2=v^2 then (q:ℝ) else 0) else 1)=
      if s.1=z then (q:ℝ)*(if s.2=0 then 1 else 2) else (q:ℝ) := by
    by_cases eq : s.1=z
    · simp only [if_pos eq,←same_ordinate odd,mul_sum]
      apply sum_congr rfl;intro v _;split <;> ring
    · simp [eq,ZMod.card]
  simp_rw [inner]
  rw [sum_single_change]
  split <;> ring

theorem second (odd : (2:K q)≠0) :
    ∑ab : Pair q,(count ab)^2=(q:ℝ)^4+(q:ℝ)^3-(q:ℝ)^2 := by
  rw [energy_as_pairs]
  simp_rw [row_moment odd]
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have last : ∑v : K q,(if v=0 then (0:ℝ) else (q:ℝ))=(q:ℝ)*q+(0-q) := by
    simpa only [eq_comm] using sum_single_change (q:=q) 0 0 q
  simp_rw [last]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul];ring

theorem variance (odd : (2:K q)≠0) :
    ∑ab : Pair q,(count ab-(q:ℝ))^2=(q:ℝ)^3-(q:ℝ)^2 := by
  have expand (ab : Pair q) : (count ab-(q:ℝ))^2=(count ab)^2-2*count ab*q+(q:ℝ)^2 := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,second odd,first,sum_const,
    card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  ring

def small (q : ℕ) [Fact q.Prime] := (univ : Finset (Pair q)).filter (fun ab=>count ab<(q:ℝ)/2)
theorem scarce (odd : (2:K q)≠0) : ((small q).card:ℝ)≤4*(q:ℝ) := by
  have price : ∑ab∈small q,((q:ℝ)/2)^2≤∑ab : Pair q,(count ab-(q:ℝ))^2 := by
    apply (sum_le_sum (g:=fun ab : Pair q=>(count ab-(q:ℝ))^2) _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _))
    intro ab h
    have lo := (mem_filter.mp h).2
    have one : (q:ℝ)/2≤(q:ℝ)-count ab := by linarith only [lo]
    have b:=pow_le_pow_left₀ (by positivity : 0≤(q:ℝ)/2) one 2
    change _≤(count ab-(q:ℝ))^2
    nlinarith only [b]
  rw [variance odd,sum_const,nsmul_eq_mul] at price
  have pos : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos pos)).mp
  nlinarith only [price,sq_nonneg (q:ℝ)]

end EllipticAffineVariance
