module

public import EulerLogBound
public import RoundedPrimePhases
public import DyadicSaddle

@[expose] public section

/-! Astra 6.2. The normalized saddle law on the actual positive smooth
integers and the Euler factors of its logarithmic characteristic function. -/
noncomputable section
namespace TiltedEuler
open Complex Polynomial Finset CharacterPhases RoundedPrimePhases
open scoped Classical BigOperators

abbrev Smooth (y : ℕ) := (y+1).smoothNumbers
def atom (β : ℝ) (n : ℕ) := Real.exp (-β*Real.log n)
def partition (y : ℕ) (β : ℝ) := ∏p∈(y+1).primesBelow,(1-atom β p)⁻¹
def prob (y : ℕ) (β : ℝ) (m : Smooth y) := atom β m.val/partition y β
def factor (a θ : ℝ) : ℂ := (1-(a:ℂ))/(1-(a:ℂ)*wave θ)
def characteristic (y : ℕ) (β v : ℝ) := ∏p∈(y+1).primesBelow,factor (atom β p) (v*Real.log p)

theorem atomSmall {β : ℝ} (bp : 0<β) {p : ℕ} (pp : p.Prime) : 0<atom β p ∧ atom β p<1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr bp)
    (Real.log_pos (by exact_mod_cast pp.one_lt)))⟩

theorem partitionPos (y : ℕ) {β : ℝ} (bp : 0<β) : 0<partition y β :=
  prod_pos (fun _ hp => inv_pos.mpr (sub_pos.mpr (atomSmall bp (Nat.prime_of_mem_primesBelow hp)).2))

theorem principalCoefficient {n : ℕ} (np : 0<n) (β v : ℝ) :
    SmoothEulerSeries.coefficient (1:Character 1) ((β:ℂ)-(v:ℂ)*I) n =
      (atom β n:ℂ)*wave (v*Real.log n) := by
  have unit : ((1:Character 1) (n:ZMod 1):ℂ)=1 := by rw [Subsingleton.elim (n:ZMod 1) 1,map_one]
  have nz : (n:ℂ)≠0 := by exact_mod_cast np.ne'
  have lg : Complex.log (n:ℂ)=(Real.log n:ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)).symm
  change (1:Character 1) (n:ZMod 1)*(n:ℂ)^(-((β:ℂ)-(v:ℂ)*I))=_
  rw [unit,one_mul,cpow_def_of_ne_zero nz,lg,atom,Complex.ofReal_exp,wave,←Complex.exp_add]
  congr 1;push_cast;ring

theorem original (y : ℕ) {β : ℝ} (bp : 0<β) (v : ℝ) :
    HasSum (fun m : Smooth y => (prob y β m:ℂ)*wave (v*Real.log (m.val:ℝ)))
      (characteristic y β v) := by
  have sp : 0<((β:ℂ)-(v:ℂ)*I).re := by simpa using bp
  have h := ((SmoothEulerSeries.series (1:Character 1) y sp).2).div_const (partition y β:ℂ)
  convert h using 1
  · funext m
    rw [principalCoefficient (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers m.property))]
    unfold prob
    push_cast;ring
  · unfold SmoothEulerSeries.product characteristic partition
    push_cast
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    rw [principalCoefficient (Nat.prime_of_mem_primesBelow hp).pos]
    unfold factor
    simp only [div_eq_mul_inv,inv_inv,mul_comm]

theorem normalized (y : ℕ) {β : ℝ} (bp : 0<β) : HasSum (prob y β) 1 := by
  have one (p : ℕ) (hp : p∈(y+1).primesBelow) : factor (atom β p) 0=1 := by
    have h : (1-(atom β p:ℂ))≠0 := sub_ne_zero.mpr
      (by exact_mod_cast (atomSmall bp (Nat.prime_of_mem_primesBelow hp)).2.ne')
    simp [factor,wave,div_self h]
  apply Complex.hasSum_ofReal.mp
  have cf : characteristic y β 0=1 := by
    unfold characteristic;apply prod_eq_one;intro p hp;rw [zero_mul];exact one p hp
  simpa only [cf,zero_mul,wave,Complex.ofReal_zero,Complex.exp_zero,mul_one,Complex.ofReal_one] using original y bp 0

theorem wavePower (θ : ℝ) (j : ℕ) : (wave θ)^j=wave (j*θ) := by
  unfold wave
  rw [←Complex.exp_nat_mul]
  push_cast;ring_nf

def coefficient (a : ℝ) (j : ℕ) : ℝ := a^j/j
def term (a θ : ℝ) (j : ℕ) : ℂ := (coefficient a j:ℂ)*(wave (j*θ)-1)
def logLocal (a θ : ℝ) := Complex.log (1-(a:ℂ))-Complex.log (1-(a:ℂ)*wave θ)

theorem expansion {a : ℝ} (az : 0≤a) (ao : a<1) (θ : ℝ) :
    HasSum (term a θ) (logLocal a θ) := by
  have z : ‖(a:ℂ)‖<1 := by simpa [Real.norm_eq_abs,_root_.abs_of_nonneg az] using ao
  have h := (Complex.hasSum_taylorSeries_neg_log (z:=(a:ℂ)*wave θ)
    (by simpa only [norm_mul,waveNorm,mul_one] using z)).sub (Complex.hasSum_taylorSeries_neg_log z)
  convert h using 1
  · funext j
    simp only [term,coefficient,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
      mul_pow,wavePower]
    ring
  · unfold logLocal;abel

theorem logarithm {a : ℝ} (az : 0≤a) (ao : a<1) (θ : ℝ) : Complex.exp (logLocal a θ)=factor a θ := by
  have small : ‖(a:ℂ)*wave θ‖<1 := by simpa only [norm_mul,waveNorm,mul_one,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg az] using ao
  have non : 1-(a:ℂ)*wave θ≠0 := by intro e; rw [←sub_eq_zero.mp e,norm_one] at small;exact lt_irrefl _ small
  have a1 : 1-(a:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast ao.ne')
  rw [logLocal,Complex.exp_sub,Complex.exp_log a1,Complex.exp_log non,factor]

theorem logProduct (y : ℕ) {β : ℝ} (bp : 0<β) (v : ℝ) :
    Complex.exp (∑p∈(y+1).primesBelow,logLocal (atom β p) (v*Real.log p))=characteristic y β v := by
  rw [Complex.exp_sum]
  apply prod_congr rfl
  intro p hp
  obtain ⟨z,o⟩ := atomSmall bp (Nat.prime_of_mem_primesBelow hp)
  exact logarithm z.le o _

end TiltedEuler
#print axioms TiltedEuler.original
#print axioms TiltedEuler.normalized
#print axioms TiltedEuler.logProduct
