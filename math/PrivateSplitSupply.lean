module

public import PrivateSplitCharacter
public import ArithmeticStripSource

@[expose] public section

/-! Astra 6.2. Count the unramified split primes for the actual class
sampler by combining the principal and primitive nonprincipal prefixes. -/
noncomputable section
namespace PrivateSplitSupply
open Finset Real CharacterPhases PrivateSplitCharacter ImprimitiveEuler DirichletCharacter
open PrimePowerRemoval EulerPrimeShells RoundedPrimePhases
open scoped BigOperators Classical

def allPrimes (n : ℕ) := (Icc 1 n).filter Nat.Prime
def accepts (M p : ℕ) : Prop := p.Coprime (4*M) ∧ jacobiSym (-(M:ℤ)) p=1
def logMass (P : Finset ℕ) := ∑p∈P,Real.log p
def primesIn (M a b : ℕ) := (PrimeCharacteristic.primes a b).filter (accepts M)

theorem ramified {m : ℕ} (mp : 0<m) (P : Finset ℕ) (prime : ∀p∈P,p.Prime) :
    logMass (P.filter (·∣m))≤Real.log m := by
  let R := P.filter (·∣m)
  have sub : R⊆m.primeFactors := fun p ph => Nat.mem_primeFactors.mpr
    ⟨prime p (mem_filter.mp ph).1,(mem_filter.mp ph).2,mp.ne'⟩
  have dv := (prod_dvd_prod_of_subset R m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
  have pos : 0<∏p∈R,p := prod_pos (fun p ph => (prime p (mem_filter.mp ph).1).pos)
  have lg := Real.log_le_log ((show 0<((∏p∈R,p:ℕ):ℝ) from Nat.cast_pos.mpr pos)) (Nat.cast_le.mpr (Nat.le_of_dvd mp dv))
  rw [Nat.cast_prod,Real.log_prod (fun p ph => Nat.cast_ne_zero.mpr ((prime p (mem_filter.mp ph).1).ne_zero))] at lg
  exact lg

theorem primitiveAt (M : ℕ) [NeZero M] (odd : Odd M) {p : ℕ} (pr : p.Prime) (cop : p.Coprime (4*M)) :
    (character M).primitiveCharacter p=(jacobiSym (-(M:ℤ)) p:ℂ) := by
  let χ := character M
  have mpos : 0<4*M := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne M))
  have lift := (primitiveLift χ mpos (nonprincipal M odd)).2.2.2.2
  have un := (ZMod.isUnit_iff_coprime p (4*M)).mpr cop
  have value := changeLevel_eq_cast_of_dvd χ.primitiveCharacter (conductor_dvd_level χ) un.unit
  rw [un.unit_spec,ZMod.cast_natCast (conductor_dvd_level χ),←lift] at value
  exact value.symm.trans (primeValue M odd pr cop)

theorem balance (M : ℕ) [NeZero M] (odd : Odd M) (P : Finset ℕ) (prime : ∀p∈P,p.Prime) :
    let ψ := (character M).primitiveCharacter
    |2*logMass (P.filter (accepts M))-logMass P-∑p∈P,(ψ p).re*Real.log p|≤2*Real.log (4*M:ℕ) := by
  intro ψ
  let b (p : ℕ) := (if accepts M p then 2 else 0:ℝ)-1-(ψ p).re
  have point (p : ℕ) (ph : p∈P) : |b p|≤ if p∣4*M then 2 else 0 := by
    by_cases dv : p∣4*M
    · have no : ¬accepts M p := fun h => (prime p ph).coprime_iff_not_dvd.mp h.1 dv
      have abs := (Complex.abs_re_le_norm (ψ p)).trans (ψ.norm_le_one _)
      have a := abs_le.mp abs
      dsimp only [b];rw [if_neg no,if_pos dv,abs_le];constructor <;> linarith only [a.1,a.2]
    · have cop := (prime p ph).coprime_iff_not_dvd.mpr dv
      have mc := (cop.coprime_dvd_right (dvd_mul_left M 4)).symm
      have cop' : (-(M:ℤ)).gcd p=1 := by simpa [Int.gcd_eq_natAbs] using mc
      have val := primitiveAt M odd (prime p ph) cop
      change ψ p=_ at val
      rcases jacobiSym.eq_one_or_neg_one cop' with yes|no
      · have ac : accepts M p := ⟨cop,yes⟩
        dsimp only [b];rw [if_pos ac,val,yes,if_neg dv];norm_num
      · have ac : ¬accepts M p := fun a => (by decide : (-1:ℤ)≠1) (no.symm.trans a.2)
        dsimp only [b];rw [if_neg ac,val,no,if_neg dv];norm_num
  have eq : 2*logMass (P.filter (accepts M))-logMass P-(∑p∈P,(ψ p).re*Real.log p)=
      ∑p∈P,b p*Real.log p := by
    rw [logMass,logMass,sum_filter,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl;intro p _;by_cases h : accepts M p <;> simp [b,h] <;> ring
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑p∈P,(if p∣4*M then 2 else 0:ℝ)*Real.log p := by
      apply sum_le_sum;intro p ph;rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (point p ph) (Real.log_natCast_nonneg _)
    _ = 2*logMass (P.filter (·∣4*M)) := by
      rw [logMass,sum_filter,mul_sum];apply sum_congr rfl;intro p _;split <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (ramified (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne M))) P prime) (by norm_num)

theorem atZero {m : ℕ} (χ : Character m) (n : ℕ) :
    (primePrefix χ 0 n).re=∑p∈allPrimes n,(χ p).re*Real.log p := by
  simp only [primePrefix,partialSum,allPrimes,sum_filter,Complex.re_sum,ordinary,neg_zero,zero_mul,wave,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  apply sum_congr rfl;intro j _;by_cases pr : j.Prime <;> simp only [pr,if_true,if_false,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re]

theorem ordinaryZero (n : ℕ) : (partialSum (ordinary 0) n).re=logMass (allPrimes n) := by
  simp only [partialSum,logMass,allPrimes,sum_filter,Complex.re_sum,ordinary,zero_mul,wave,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  apply sum_congr rfl;intro j _;by_cases pr : j.Prime <;> simp only [pr,if_true,if_false,Complex.ofReal_re,Complex.zero_re]

def powerError (n : ℕ) := Real.sqrt n*(Nat.log 2 n:ℕ)*Real.log n
def budget (C : ℝ) (m n : ℕ) :=
  C*EulerCutoff.size m 0*((n+1:ℕ):ℝ)^((3:ℝ)/5)+2*powerError n+2*Real.log m+3

theorem prefixBound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C:ℝ,0≤C ∧ ∀(M n : ℕ) [NeZero M],Odd M → 2≤n →
      |2*logMass ((allPrimes n).filter (accepts M))-(n:ℝ)|≤budget C (4*M) n := by
  let K := ((4*(8:ℝ)^(2*MangoldtStrip.d))*(2/MangoldtStrip.d))*
    (DiscStripSource.scale*(MangoldtStrip.growthConst*EulerCutoff.size 1 0))
  have kz : 0≤K := by
    dsimp only [K];have := MangoldtStrip.dpos;have := DiscStripSource.scaleNonneg
    have := MangoldtStrip.growthPos;have := MangoldtStrip.sizeOne Nat.zero_lt_one (0:ℝ);positivity
  have src : MangoldtStrip.Source DiscStripSource.scale := by
    apply DiscStripSource.characters;intro m mp χ non prim
    exact ⟨_,ArithmeticStripSource.characters grh mp χ non prim,
      fun z zr => CharacterAbel.logAtRight mp χ (by rw [zr];norm_num)⟩
  obtain ⟨A,az,twist⟩ := MangoldtStrip.weak DiscStripSource.scaleNonneg src
  refine ⟨K+A,add_nonneg kz az,?_⟩
  intro M n inst odd big
  let χ := character M
  let ψ := χ.primitiveCharacter
  let m := 4*M
  let B := ((n+1:ℕ):ℝ)^((3:ℝ)/5)
  let S := EulerCutoff.size m 0
  have np : 0<n := by omega
  have mp : 0<m := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne M))
  have S1 : 1≤S := MangoldtStrip.sizeOne mp _
  have np1 : (1:ℝ)≤n := by exact_mod_cast np
  have next : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast (show 1≤n+1 by omega)
  have coeff : 0≤MangoldtStrip.left+2*MangoldtStrip.d ∧ MangoldtStrip.left+2*MangoldtStrip.d≤(3:ℝ)/5 := by
    norm_num [MangoldtStrip.left,MangoldtStrip.d,SmoothPrefixTransfer.eta]
  have exp1 : ((n+1:ℕ):ℝ)^(MangoldtStrip.left+2*MangoldtStrip.d)≤B := Real.rpow_le_rpow_of_exponent_le next coeff.2
  have exp2 : (n:ℝ)^EulerCutoff.tau≤B :=
    (Real.rpow_le_rpow_of_exponent_le np1 (by norm_num [EulerCutoff.tau,EulerCutoff.delta,SmoothPrefixTransfer.sigma,SmoothPrefixTransfer.eta] :
      EulerCutoff.tau≤(3:ℝ)/5)).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast;linarith) (by norm_num))
  have Bz : 0≤B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨qp,qle,non,prim,_⟩ := primitiveLift χ mp (nonprincipal M odd)
  have sl : EulerCutoff.size χ.conductor 0≤S := by
    dsimp only [EulerCutoff.size,S];apply add_le_add_right
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr qle) (by positivity))
  have nc := (removePowers ψ 0 np).trans (add_le_add_left (twist _ qp ψ non prim 0 n big) _)
  have fc := mul_le_mul (mul_le_mul_of_nonneg_left sl az) exp2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg az (zero_le_one.trans S1))
  have t : |∑p∈allPrimes n,(ψ p).re*Real.log p|≤(A*S)*B+powerError n := by
    rw [←atZero]
    exact (Complex.abs_re_le_norm _).trans (nc.trans (add_le_add_left fc _))
  have a := PrincipalStrip.weak DiscStripSource.scaleNonneg (ArithmeticStripSource.principalStrip rh) 0 np
  have vmain : PrimeLogTransform.main 0 n=(n:ℂ) := by simp [PrimeLogTransform.main,PrimeLogTransform.phase,PrimeLogTransform.slope,wave]
  simp only [vmain,neg_zero] at a
  change ‖partialSum (mangoldt 0) n-(n:ℂ)‖≤K*((n+1:ℕ):ℝ)^(MangoldtStrip.left+2*MangoldtStrip.d)+3 at a
  have a' := a.trans (add_le_add_left (mul_le_mul_of_nonneg_left exp1 kz) 3)
  have powers := PrimePowerRemoval.error 0 np
  have total : |logMass (allPrimes n)-(n:ℝ)|≤K*B+3+powerError n := by
    have raw := norm_add_le (partialSum (ordinary 0) n-partialSum (mangoldt 0) n) (partialSum (mangoldt 0) n-(n:ℂ))
    rw [sub_add_sub_cancel,norm_sub_rev (partialSum (ordinary 0) n) (partialSum (mangoldt 0) n)] at raw
    have re := Complex.abs_re_le_norm (partialSum (ordinary 0) n-(n:ℂ))
    rw [Complex.sub_re,Complex.natCast_re,ordinaryZero] at re
    linarith only [re,raw,powers,a',show Real.sqrt n*(Nat.log 2 n:ℕ)*Real.log n=powerError n from rfl]
  have debit := balance M odd (allPrimes n) (fun _ hp => (mem_filter.mp hp).2)
  change |2*logMass ((allPrimes n).filter (accepts M))-logMass (allPrimes n)-∑p∈allPrimes n,(ψ p).re*Real.log p|≤_ at debit
  have add := abs_add_three (2*logMass ((allPrimes n).filter (accepts M))-logMass (allPrimes n)-∑p∈allPrimes n,(ψ p).re*Real.log p)
    (logMass (allPrimes n)-(n:ℝ)) (∑p∈allPrimes n,(ψ p).re*Real.log p)
  rw [show 2*logMass ((allPrimes n).filter (accepts M))-logMass (allPrimes n)-(∑p∈allPrimes n,(ψ p).re*Real.log p)+
    (logMass (allPrimes n)-(n:ℝ))+(∑p∈allPrimes n,(ψ p).re*Real.log p)=2*logMass ((allPrimes n).filter (accepts M))-(n:ℝ) by ring] at add
  have more := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right kz S1) Bz
  change _≤(K+A)*S*B+2*powerError n+2*Real.log m+3
  linarith only [add,debit,total,t,more,show (K+A)*S*B=K*S*B+(A*S)*B by ring]

end PrivateSplitSupply
#print axioms PrivateSplitSupply.balance
#print axioms PrivateSplitSupply.prefixBound
