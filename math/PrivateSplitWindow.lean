module

public import PrivateSplitSupply
public import TiltedLimits
public import RecognitionScale

@[expose] public section

/-! Astra 6.2. Uniform dyadic split-prime supply even for varying input
moduli. The count and the square test refer to the actual quadratic order. -/
noncomputable section
namespace PrivateSplitWindow
open Filter Real Finset PrivateSplitSupply
open scoped Classical BigOperators Topology

theorem budgetSmall {C ε : ℝ} (cz : 0≤C) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀m : ℕ,0<m → Real.log m≤(n:ℝ)^(1/10:ℝ) →
      budget C m n≤ε*(n:ℝ) := by
  let K := 8*C+10
  have tiny := TiltedLimits.powers (K/ε) (7/10) 1 (by norm_num)
  have l := TiltedLimits.logBudget 1 (by norm_num : (0:ℝ)<1/10)
  have lift : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lift.eventually tiny,lift.eventually l,eventually_ge_atTop (1:ℕ)] with n price lg np
  simp only [Real.rpow_one] at price
  simp only [one_mul] at lg
  intro m mp modsize
  let x : ℝ := n
  let h := x^(1/10:ℝ)
  have one : 1≤x := by dsimp only [x];exact_mod_cast np
  have xp : 0<x := zero_lt_one.trans_le one
  have hn : 1≤h := Real.one_le_rpow one (by norm_num)
  have h7 : h≤x^(7/10:ℝ) := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have p7 : 1≤x^(7/10:ℝ) := hn.trans h7
  have th : h*(x^((3:ℝ)/5))=x^(7/10:ℝ) := by rw [←Real.rpow_add xp];norm_num
  have sh : Real.sqrt x*h*h=x^(7/10:ℝ) := by rw [Real.sqrt_eq_rpow,←Real.rpow_add xp,←Real.rpow_add xp];norm_num
  have sm : EulerCutoff.size m 0≤4*h := by
    simp only [EulerCutoff.size,abs_zero,add_zero,Real.log_mul (Nat.cast_ne_zero.mpr mp.ne') (by norm_num : (2:ℝ)≠0)]
    linarith only [modsize,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hn]
  have bt : ((n+1:ℕ):ℝ)^((3:ℝ)/5)≤2*x^((3:ℝ)/5) := by
    have bound : ((n+1:ℕ):ℝ)≤2*x := by push_cast;change x+1≤2*x;linarith only [one]
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) bound (by norm_num : (0:ℝ)≤3/5)).trans
    rw [Real.mul_rpow (by norm_num) xp.le]
    have two := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (3:ℝ)/5≤1)
    rw [Real.rpow_one] at two
    exact mul_le_mul_of_nonneg_right two (Real.rpow_nonneg xp.le _)
  have pp := mul_le_mul (mul_le_mul_of_nonneg_left sm cz) bt (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg cz (by positivity))
  have lp := Real.log_natCast_nonneg n
  have p2 := (RecognitionScale.log2count n).trans (mul_le_mul_of_nonneg_left lg (by norm_num))
  have pe := mul_le_mul (mul_le_mul_of_nonneg_left p2 (Real.sqrt_nonneg x)) lg lp
    (mul_nonneg (Real.sqrt_nonneg x) (show 0≤2*h by positivity))
  change powerError n≤Real.sqrt x*(2*h)*h at pe
  change Real.log m≤h at modsize
  have top : budget C m n≤K*x^(7/10:ℝ) := by
    unfold budget;dsimp only [K]
    nlinarith only [pp,pe,modsize,h7,p7,sh,show C*(4*h)*(2*x^(3/5:ℝ))=8*C*(x^(7/10:ℝ)) by rw [←th];ring]
  have paid := mul_le_mul_of_nonneg_right price ep.le
  change (K/ε*x^(7/10:ℝ))*ε≤x*ε at paid
  rw [show K/ε*x^(7/10:ℝ)*ε=K*x^(7/10:ℝ) by field_simp [ep.ne']] at paid
  exact top.trans (paid.trans_eq (mul_comm _ _))

theorem subtract (M a b : ℕ) (ab : a≤b) :
    logMass ((allPrimes b).filter (accepts M))-logMass ((allPrimes a).filter (accepts M))=logMass (primesIn M a b) := by
  let A := (allPrimes a).filter (accepts M)
  let R := primesIn M a b
  have union : A∪R=(allPrimes b).filter (accepts M) := by
    ext p;simp only [A,R,allPrimes,primesIn,PrimeCharacteristic.primes,mem_union,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro (⟨⟨⟨pos,lo⟩,pr⟩,ac⟩|⟨⟨⟨_,hi⟩,pr⟩,ac⟩)
      · exact ⟨⟨⟨pos,lo.trans ab⟩,pr⟩,ac⟩
      · exact ⟨⟨⟨pr.pos,hi⟩,pr⟩,ac⟩
    · rintro ⟨⟨⟨pos,hi⟩,pr⟩,ac⟩
      by_cases lo : p≤a
      · exact Or.inl ⟨⟨⟨pos,lo⟩,pr⟩,ac⟩
      · exact Or.inr ⟨⟨⟨lt_of_not_ge lo,hi⟩,pr⟩,ac⟩
  have dis : Disjoint A R := disjoint_left.mpr (fun p ha hr => by
    have lower : a < p := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
    exact (not_le_of_gt lower) (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).2)
  rw [←union,logMass,sum_union dis]
  change logMass A+logMass R-logMass A=logMass R
  ring

theorem dyadic (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ a : ℕ in atTop,∀(M : ℕ) [NeZero M],Odd M → Real.log (4*M:ℕ)≤(a:ℝ)^(1/10:ℝ) →
      |2*logMass (primesIn M a (2*a))-(a:ℝ)|≤ε*a := by
  obtain ⟨C,cz,h⟩ := prefixBound rh grh
  obtain ⟨cut,bud⟩ := eventually_atTop.mp (budgetSmall cz (div_pos ep (by norm_num : (0:ℝ)<3)))
  filter_upwards [eventually_ge_atTop cut,eventually_ge_atTop (2:ℕ)] with a ac ap
  intro M inst odd msmall
  have ab : a≤2*a := by omega
  have mp : 0<4*M := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne M))
  have sm := msmall.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ab) (by norm_num : (0:ℝ)≤1/10))
  have l := (h M a odd ap).trans (bud a ac _ mp msmall)
  have r := (h M (2*a) odd (ap.trans ab)).trans (bud _ (ac.trans ab) _ mp sm)
  rw [←subtract M a (2*a) ab]
  have tri := abs_sub (2*logMass ((allPrimes (2*a)).filter (accepts M))-((2*a:ℕ):ℝ))
    (2*logMass ((allPrimes a).filter (accepts M))-(a:ℝ))
  push_cast at tri r
  rw [show 2*(logMass ((allPrimes (2*a)).filter (accepts M))-logMass ((allPrimes a).filter (accepts M)))-(a:ℝ)=
    (2*logMass ((allPrimes (2*a)).filter (accepts M))-2*a)-(2*logMass ((allPrimes a).filter (accepts M))-(a:ℝ)) by ring]
  linarith only [tri,l,r]

end PrivateSplitWindow
#print axioms PrivateSplitWindow.dyadic
