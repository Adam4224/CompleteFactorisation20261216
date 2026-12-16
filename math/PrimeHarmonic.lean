module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Coarse two-sided bounds for the log-weighted prime harmonic
sum, needed for saddle variation. They use only Legendre's factorial identity
and the elementary primorial upper bound. -/
namespace PrimeHarmonic
open Finset Real
open scoped BigOperators

noncomputable def H (n : ℕ) := ∑ p∈(n+1).primesBelow,Real.log p/(p:ℝ)
noncomputable def θ (n : ℕ) := ∑ p∈(n+1).primesBelow,Real.log p

theorem thetaUpper (n : ℕ) : θ n ≤ (n:ℝ)*Real.log 4 := by
  have eq : (primorial n:ℝ) = ∏ p∈(n+1).primesBelow,(p:ℝ) := by simp only [primorial,Nat.primesBelow,Nat.cast_prod]
  have bound : (primorial n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast primorial_le_four_pow n
  have logb := Real.log_le_log (by exact_mod_cast primorial_pos n) bound
  rw [eq,Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).ne_zero),Real.log_pow] at logb
  exact logb

theorem factorialLog (n : ℕ) :
    Real.log (n.factorial:ℝ)=∑ p∈(n+1).primesBelow,(multiplicity p n.factorial:ℝ)*Real.log p := by
  have set : n.factorial.primeFactors=(n+1).primesBelow := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesBelow]
    constructor
    · rintro ⟨pr,dv,_⟩; exact ⟨Nat.lt_succ_of_le (pr.dvd_factorial.mp dv),pr⟩
    · rintro ⟨le,pr⟩; exact ⟨pr,pr.dvd_factorial.mpr (Nat.le_of_lt_succ le),Nat.factorial_ne_zero _⟩
  have eq : (∏ p∈n.factorial.primeFactors,p^(n.factorial.factorization p))=n.factorial :=
    by simpa only [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n))
  rw [set] at eq
  have cast := congrArg (fun a : ℕ => (a:ℝ)) eq
  push_cast at cast
  rw [← cast,Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).ne_zero))]
  apply sum_congr rfl
  intro p hp
  rw [Real.log_pow,Nat.factorization_def _ (Nat.prime_of_mem_primesBelow hp)]

theorem valuations (n p : ℕ) (pp : p.Prime) :
    (n:ℝ)/p ≤ (multiplicity p n.factorial:ℝ)+1 ∧
    (multiplicity p n.factorial:ℝ) ≤ 2*(n:ℝ)/p := by
  letI : Fact p.Prime := ⟨pp⟩
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp.pos
  have first : n/p≤multiplicity p n.factorial := by
    rw [← multiplicity_mul_div_factorial (p:=p) n,multiplicity_factorial_mul]
    omega
  have high : (p-1)*multiplicity p n.factorial≤n := (pp.sub_one_mul_multiplicity_factorial (n := n)).le.trans (Nat.sub_le _ _)
  have high' : ((p:ℝ)-1)*(multiplicity p n.factorial:ℝ)≤n := by
    have eq : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by rw [Nat.cast_sub pp.one_lt.le,Nat.cast_one]
    rw [← eq]; exact_mod_cast high
  constructor
  · apply (div_le_iff₀ pp').mpr
    have lo := (Nat.lt_mul_div_succ n pp.pos).le.trans (Nat.mul_le_mul_left p (Nat.add_le_add_right first 1))
    have lo' : (n:ℝ)≤(p:ℝ)*((multiplicity p n.factorial:ℝ)+1) := by exact_mod_cast lo
    linarith
  · apply (le_div_iff₀ pp').mpr
    have h2 : (2:ℝ)≤p := by exact_mod_cast pp.two_le
    nlinarith only [high',mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (multiplicity p n.factorial) : (0:ℝ)≤_)]

theorem upper (n : ℕ) (np : 0<n) : H n ≤ Real.log n + Real.log 4 := by
  have prime (p) (h : p∈(n+1).primesBelow) := Nat.prime_of_mem_primesBelow h
  have one (p) (h : p∈(n+1).primesBelow) :
      (n:ℝ)*(Real.log p/p)≤(multiplicity p n.factorial:ℝ)*Real.log p+Real.log p := by
    have lg := Real.log_nonneg (by exact_mod_cast (prime p h).one_lt.le : (1:ℝ)≤p)
    have b := mul_le_mul_of_nonneg_right (valuations n p (prime p h)).1 lg
    simpa only [div_eq_mul_inv,add_mul,one_mul,mul_assoc,mul_left_comm,mul_comm] using b
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,← factorialLog] at all
  have power : (n.factorial:ℝ)≤(n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have lg := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) power
  rw [Real.log_pow] at lg
  change (n:ℝ)*H n≤Real.log (n.factorial:ℝ)+θ n at all
  apply le_of_mul_le_mul_left (a:=(n:ℝ)) _ (by exact_mod_cast np)
  linarith only [all,thetaUpper n,lg]

theorem lowerEven (n : ℕ) (np : 0<n) : Real.log n/4 ≤ H (2*n) := by
  let m := 2*n
  have one (p) (h : p∈(m+1).primesBelow) :
      (multiplicity p m.factorial:ℝ)*Real.log p ≤ 2*(m:ℝ)*(Real.log p/p) := by
    have pp := Nat.prime_of_mem_primesBelow h
    have lg := Real.log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ)≤p)
    have b := mul_le_mul_of_nonneg_right (valuations m p pp).2 lg
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using b
  have upper := sum_le_sum one
  rw [← factorialLog,← mul_sum] at upper
  change Real.log (m.factorial:ℝ)≤2*(m:ℝ)*H m at upper
  have first := Nat.factorial_mul_pow_sub_le_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at first
  have nat : n^n ≤ m.factorial := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)).trans first
  have rr : (n:ℝ)^n≤(m.factorial:ℝ) := by exact_mod_cast nat
  have fromPow := Real.log_le_log (pow_pos (by exact_mod_cast np) n) rr
  rw [Real.log_pow] at fromPow
  have eq : (m:ℝ)=2*(n:ℝ) := by dsimp [m];push_cast;rfl
  rw [eq] at upper
  apply le_of_mul_le_mul_left (a:=(n:ℝ)) _ (by exact_mod_cast np)
  change _≤(n:ℝ)*H m
  linarith only [fromPow,upper]

theorem dyadicBand (e : ℕ) (wide : 64≤e) :
    let y : ℕ := 2^e
    let b : ℕ := 2^(e/16)
    (Real.log (y:ℝ))/8 ≤ ∑ p∈(y+1).primesBelow.filter (fun p => b<p),Real.log p/(p:ℝ) := by
  intro y b
  have nz : 0<2^(e-1) := pow_pos (by decide : 0<2) _
  have ey : 2*2^(e-1)=y := by
    change _=2^e
    rw [← pow_succ']; congr 1;omega
  have low := lowerEven _ nz
  rw [ey] at low
  have high := upper b (pow_pos (by decide) _)
  have byle : b ≤ y := Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_le_self e 16)
  have es : (y+1).primesBelow.filter (fun p => ¬ b<p)=(b+1).primesBelow := by
    ext p
    simp only [mem_filter,Nat.mem_primesBelow,not_lt]
    constructor
    · rintro ⟨⟨_,hp⟩,hc⟩; exact ⟨by omega,hp⟩
    · rintro ⟨hc,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩
  have split := sum_filter_add_sum_filter_not (y+1).primesBelow (fun p => b<p) (fun p => Real.log p/(p:ℝ))
  rw [es] at split
  change _+H b=H y at split
  have logy : Real.log (y:ℝ)=(e:ℝ)*Real.log 2 := by dsimp only [y];rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have logb : Real.log (b:ℝ)=((e/16:ℕ):ℝ)*Real.log 2 := by dsimp only [b];rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have log4 : Real.log 4=2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1; norm_num
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_sub (by omega : 1≤e),Nat.cast_one] at low
  rw [logb,log4] at high
  rw [logy]
  have count : ((e/16:ℕ):ℝ)*16≤(e:ℝ) := by exact_mod_cast Nat.div_mul_le_self e 16
  have ew : (64:ℝ)≤e := by exact_mod_cast wide
  have pos : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  rw [eq_sub_of_add_eq split]
  have a := mul_le_mul_of_nonneg_right count pos
  have b' := mul_le_mul_of_nonneg_right ew pos
  nlinarith only [low,high,a,b',pos]

end PrimeHarmonic
#print axioms PrimeHarmonic.upper
#print axioms PrimeHarmonic.lowerEven
#print axioms PrimeHarmonic.dyadicBand
