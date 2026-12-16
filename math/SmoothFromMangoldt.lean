module

public import EulerFromPrimes

@[expose] public section

/-! Astra 6.2. From the nonprincipal shifted von Mangoldt estimate
(Lagarias--Soundararajan, Lemma 5.3, (5.4)) to the exact input of
the ordinary and weighted progression estimates of the paper. -/
noncomputable section
namespace SmoothFromMangoldt
open Finset CharacterPhases EulerPrimeShells EulerCutoff SmoothPrefixTransfer
open scoped BigOperators Classical

def MangoldtBound (C : ℝ) : Prop :=
  ∀m : ℕ,1<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ → ∀(t : ℝ) (n : ℕ),2≤n →
    ‖mangoldtPrefix χ t n‖≤C*Real.sqrt n*Real.log n*Real.log ((m:ℝ)*n*(2+|t|))

def theta : ℝ := eta/4

theorem logTwo (n : ℕ) (np : 0<n) : ((Nat.log 2 n):ℝ)≤Real.log n/Real.log 2 := by
  have lt : 0<Real.log 2 := Real.log_pos (by norm_num)
  have z := Nat.pow_log_le_self 2 np.ne'
  have q := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 n)) (show (2:ℝ)^(Nat.log 2 n)≤n by exact_mod_cast z)
  rw [Real.log_pow] at q
  exact (le_div_iff₀ lt).mpr q

theorem scalar {C U L z θ : ℝ} (cz : 0≤C) (u1 : 1≤U) (lz : 0≤L)
    (z1 : 1≤z) (tp : 0<θ) (cap : L≤z/θ) :
    C*L*(L+U)+L^2/Real.log 2≤(C/θ+C/θ^2+1/(θ^2*Real.log 2))*U*z^2 := by
  have t2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have uz := zero_le_one.trans u1
  have zz := zero_le_one.trans z1
  have sq := pow_le_pow_left₀ lz cap 2
  have c1 : L≤z^2/θ := cap.trans (div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right z1 zz] : z≤z^2) tp.le)
  have c2 : L^2≤z^2/θ^2 := sq.trans_eq (div_pow _ _ _)
  have uSq : z^2≤U*z^2 := le_mul_of_one_le_left (sq_nonneg z) u1
  have sqU := c2.trans (div_le_div_of_nonneg_right uSq (sq_nonneg θ))
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 uz) cz
  have b := mul_le_mul_of_nonneg_left sqU cz
  have c := div_le_div_of_nonneg_right sqU t2.le
  calc
    _ = C*(L*U)+C*L^2+L^2/Real.log 2 := by ring
    _ ≤ _ := add_le_add (add_le_add a b) c
    _ = _ := by ring

theorem primes {C : ℝ} (cz : 0≤C) (source : MangoldtBound C) :
    ∃A : ℝ,0≤A ∧ PrimeEstimate A := by
  let A := C/theta+C/theta^2+1/(theta^2*Real.log 2)
  have tp : 0<theta := by norm_num [theta,eta]
  refine ⟨A,by dsimp [A];positivity,?_⟩
  intro m mp χ non primitive t n n₂
  have m₂ : 1<m := by
    by_contra! small
    have eq : m=1 := by omega
    apply non
    letI : NeZero m := ⟨mp.ne'⟩
    apply DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
    exact (DirichletCharacter.isPrimitive_def _ |>.mp primitive).trans eq
  have np : 0<n := by omega
  have nx : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have n₁ : 1≤(n:ℝ) := by exact_mod_cast np
  have m₁ : 1≤(m:ℝ) := by exact_mod_cast mp
  let q := (m:ℝ)*(2+|t|)
  let U := size m t
  have q₁ : 1≤q := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity : 0≤2+|t|) m₁)
    linarith only [_root_.abs_nonneg t]
  have u1 : 1≤U := by change 1≤2+Real.log q;linarith only [Real.log_nonneg q₁]
  have lz := Real.log_nonneg n₁
  have sc := source m m₂ χ non primitive t n n₂
  have e : Real.log ((m:ℝ)*n*(2+|t|))≤Real.log n+U := by
    rw [show (m:ℝ)*n*(2+|t|)=(n:ℝ)*q by dsimp [q];ring,Real.log_mul nx.ne' (zero_lt_one.trans_le q₁).ne']
    change _≤Real.log n+(2+Real.log q);linarith
  have major := (removePowers χ t np).trans (add_le_add
    (sc.trans (mul_le_mul_of_nonneg_left e (by positivity)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (logTwo n np) (Real.sqrt_nonneg _)) lz))
  let z := (n:ℝ)^theta
  have factor : Real.sqrt n*z^2=(n:ℝ)^tau := by
    rw [Real.sqrt_eq_rpow,show z^2=(n:ℝ)^(theta*2) by rw [Real.rpow_mul nx.le,Real.rpow_two]]
    rw [←Real.rpow_add nx];congr 1;norm_num [tau,sigma,delta,theta,eta]
  have value := scalar cz u1 lz (Real.one_le_rpow n₁ tp.le) tp (Real.log_natCast_le_rpow_div n tp)
  change _≤A*U*z^2 at value
  apply major.trans
  calc
    _ = Real.sqrt n*(C*Real.log n*(Real.log n+U)+(Real.log n)^2/Real.log 2) := by ring
    _ ≤ Real.sqrt n*(A*U*z^2) := mul_le_mul_of_nonneg_left value (Real.sqrt_nonneg _)
    _ = (A*U)*(n:ℝ)^tau := by rw [←factor];ring

theorem sharp {C : ℝ} (cz : 0≤C) (source : MangoldtBound C) :
    ∃D : ℝ,0≤D ∧ ∀y : ℕ,SmoothPhaseBounds.PrefixBound y (1/2+loss) loss D := by
  obtain ⟨A,az,h⟩ := primes cz source
  exact EulerFromPrimes.sharpFromPrimes az h

end SmoothFromMangoldt
#print axioms SmoothFromMangoldt.sharp
