module

public import LPPPrimeProduct59
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Astra 6.2. Certified small-cutoff computations for LPP II Lemma 5.9.
The minimum occurs in the close cases at primes 11 and 13; logarithms
are enclosed by rational Taylor bounds rather than numerical decimals. -/
noncomputable section
namespace LPPPrimeProductSmall
open LPPPrimeProduct59
open scoped BigOperators
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000

private def table : Fin 22 → ℕ×ℚ×ℚ := ![
  (0,2162/1000,86940/10000),
  (2,2162/1000,86940/10000),
  (3,2162/1000,86940/10000),
  (5,2162/1000,86940/10000),
  (7,2162/1000,86940/10000),
  (11,2162/1000,86940/10000),
  (13,2332/1000,103042/10000),
  (17,2574/1000,131306/10000),
  (19,2777/1000,160791/10000),
  (23,2955/1000,192124/10000),
  (29,3116/1000,225731/10000),
  (31,3258/1000,260109/10000),
  (37,3387/1000,296061/10000),
  (41,3506/1000,333318/10000),
  (43,3612/1000,370750/10000),
  (47,3711/1000,409274/10000),
  (53,3804/1000,449054/10000),
  (59,3890/1000,489594/10000),
  (61,3971/1000,530782/10000),
  (67,4047/1000,572745/10000),
  (71,4119/1000,615420/10000),
  (73,4186/1000,658179/10000)
  ]

private def expUpper (x : ℚ) : ℚ :=
  ((∑ n∈Finset.range 8,(x/128)^n/(n.factorial:ℚ))+(x/128)^8*9/((Nat.factorial 8:ℚ)*8))^128

private theorem exp_upper (x : ℚ) (lo : 0≤x) (hi : x≤128) :
    Real.exp (x:ℝ)≤(expUpper x:ℝ) := by
  let t := (x:ℝ)/128
  have tl : 0≤t := div_nonneg (by exact_mod_cast lo) (by norm_num)
  have th : t≤1 := by
    have H : (x:ℝ)≤128 := by exact_mod_cast hi
    exact (div_le_one (by norm_num : (0:ℝ)<128)).mpr H
  have e := Real.exp_bound' tl th (n:=8) (by decide)
  have h := pow_le_pow_left₀ (Real.exp_pos t).le e 128
  rw [←Real.exp_nat_mul] at h
  have m : (128:ℕ)*t=(x:ℝ) := by dsimp only [t]; push_cast; ring
  rw [m] at h
  simpa [expUpper,t,show (8:ℝ)+1=9 by norm_num] using h

private def fractionQ (S : Finset ℕ) : ℚ := ∏ p∈S,(1-1/(p:ℚ))

private theorem fraction_cast (P : Finset ℕ) :
    (fractionQ P:ℝ)=fraction P := by
  simp [fractionQ,fraction,Rat.cast_prod]


private def products : Fin 22 → ℕ×ℕ := ![
  (1,1),
  (2,1),
  (6,2),
  (30,8),
  (210,48),
  (2310,480),
  (30030,5760),
  (510510,92160),
  (9699690,1658880),
  (223092870,36495360),
  (6469693230,1021870080),
  (200560490130,30656102400),
  (7420738134810,1103619686400),
  (304250263527210,44144787456000),
  (13082761331670030,1854081073152000),
  (614889782588491410,85287729364992000),
  (32589158477190044730,4434961926979584000),
  (1922760350154212639070,257227791764815872000),
  (117288381359406970983270,15433667505888952320000),
  (7858321551080267055879090,1018622055388670853120000),
  (557940830126698960967415390,71303543877206959718400000),
  (40729680599249024150621323470,5133855159158901099724800000)
  ]

private theorem products_exact (j : Fin 22) :
    primorial (primes (table j).1)=(products j).1 ∧
      (∏ p∈primes (table j).1, (p-1))=(products j).2 := by
  revert j
  decide

private theorem fractionQ_eq (P : Finset ℕ) (hp : ∀p∈P,0<p) :
    fractionQ P=((∏ p∈P, (p-1) : ℕ):ℚ)/(primorial P:ℚ) := by
  simp only [fractionQ,primorial,Nat.cast_prod,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hpP
  have p0 : (p:ℚ)≠0 := (Nat.cast_pos.mpr (hp p hpP)).ne'
  rw [Nat.cast_sub (hp p hpP),Nat.cast_one]
  rw [sub_div,div_self p0]

private def cert (j : Fin 22) : Prop :=
  let p := (table j).1
  let u := (table j).2.1
  let v := (table j).2.2
  (0≤u ∧ u≤128) ∧ (0≤v ∧ v≤128) ∧
    expUpper u < v ∧ expUpper v < (max (primorial (primes p)) 6000:ℚ) ∧
    1/5≤(u*fractionQ (primes p))^2

private theorem cert_all (j : Fin 22) : cert j := by
  have H := products_exact j
  unfold cert
  dsimp only
  rw [fractionQ_eq _ (fun _ h=>(Finset.mem_filter.mp h).2.pos),H.1,H.2]
  fin_cases j <;> norm_num [table,products,expUpper,Finset.sum_range_succ,Nat.factorial]

private theorem covers (x : Fin 79) : ∃ j : Fin 22, primes x.val=primes (table j).1 := by
  revert x
  decide

theorem small (x : ℕ) (h : x<79) : (1/5:ℝ)≤(value (primes x))^2 := by
  obtain ⟨i,eq⟩ := covers ⟨x,h⟩
  change primes x=primes (table i).1 at eq
  rw [eq]
  have C := cert_all i
  generalize tableEq : table i=t at *
  obtain ⟨p,u,v⟩ := t
  rw [cert,tableEq] at C
  change (0≤u ∧ u≤128) ∧ (0≤v ∧ v≤128) ∧
    expUpper u<v ∧ expUpper v<(max (primorial (primes p)) 6000:ℚ) ∧
      1/5≤(u*fractionQ (primes p))^2 at C
  change (1/5:ℝ)≤(value (primes p))^2
  obtain ⟨⟨u0,u1⟩,⟨v0,v1⟩,eu,ev,final⟩ := C
  have E₁ : Real.exp (u:ℝ)<(v:ℝ) := (exp_upper u u0 u1).trans_lt (by exact_mod_cast eu)
  have E₂ : Real.exp (v:ℝ)<max (primorial (primes p):ℝ) 6000 := by
    refine (exp_upper v v0 v1).trans_lt ?_
    have e : (expUpper v:ℝ)<((max (primorial (primes p)) 6000:ℕ):ℝ) := by exact_mod_cast ev
    simpa only [Nat.cast_max,Nat.cast_ofNat] using e
  have b : (0:ℝ)<max (primorial (primes p):ℝ) 6000 :=
    (by norm_num : (0:ℝ)<6000).trans_le (le_max_right _ _)
  have H : (v:ℝ)<Real.log (max (primorial (primes p):ℝ) 6000) := (Real.lt_log_iff_exp_lt b).mpr E₂
  have vv : (0:ℝ)≤(v:ℝ) := by exact_mod_cast v0
  have z : 0<Real.log (max (primorial (primes p):ℝ) 6000) := vv.trans_lt H
  have lu : (u:ℝ)<scale (primes p) := (Real.lt_log_iff_exp_lt z).mpr (E₁.trans H)
  have fr := fraction_pos (primes p) (fun _ hp=>(Finset.mem_filter.mp hp).2)
  have b₁ : (1/5:ℝ)≤((u:ℝ)*fraction (primes p))^2 := by
    rw [←fraction_cast]
    have h : ((1/5:ℚ):ℝ)≤(((u*fractionQ (primes p))^2:ℚ):ℝ) := Rat.cast_le.mpr final
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_pow,Rat.cast_mul] using h
  exact b₁.trans (pow_le_pow_left₀ (mul_nonneg (by exact_mod_cast u0) fr.le)
    (mul_le_mul_of_nonneg_right lu.le fr.le) 2)

end LPPPrimeProductSmall

set_option linter.hashCommand false in
#print axioms LPPPrimeProductSmall.small
