module

public import DividedCharacters

@[expose] public section

/-! Astra 6.2. Equation (9) on a positive physical interval. The single
analytic input is the smooth-prefix character estimate. Integer endpoints,
a shared content, an arbitrary divided modulus and all band weights are explicit. -/
noncomputable section
namespace SmoothPhaseBounds
open Finset Complex CharacterPhases DividedCharacters
open scoped BigOperators Classical

def PrefixBound (y : ℕ) (α ε C : ℝ) : Prop :=
  ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → ∀n : ℕ,
    ‖interval χ y 0 n‖≤C*(m:ℝ)^ε*(n:ℝ)^α

theorem intervalLimit {m : ℕ} (χ : Character m) (y a b : ℕ) (ab : a≤b)
    {α C X : ℝ} (az : 0≤α) (cz : 0≤C) (upper : (b:ℝ)≤X)
    (bound : ∀n : ℕ,‖interval χ y 0 n‖≤C*(n:ℝ)^α) :
    ‖interval χ y a b‖≤2*C*X^α := by
  have each (k : ℕ) (hk : (k:ℝ)≤X) :=
    (bound k).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k) hk az) cz)
  rw [intervalDiff χ y a b ab]
  have tri := norm_sub_le (interval χ y 0 b) (interval χ y 0 a)
  linarith only [tri,each b upper,each a ((Nat.cast_le.mpr ab).trans upper)]

theorem ordinaryBound {m : ℕ} (χ : Character m) (x len y t : ℕ) (tp : 0<t)
    {α C : ℝ} (az : 0≤α) (cz : 0≤C)
    (bound : ∀n : ℕ,‖interval χ y 0 n‖≤C*(n:ℝ)^α) :
    ‖∑n∈multiples (x+1) len t,(ScalarPopulations.ordinary y n:ℂ)*χ ((n/t:ℕ):ZMod m)‖≤
      2*C*((x+len:ℕ):ℝ)^α := by
  rw [ordinaryTwist χ x len y t tp]
  split
  · exact intervalLimit χ y _ _ (Nat.div_le_div_right (Nat.le_add_right _ _)) az cz
      (Nat.cast_le.mpr (Nat.div_le_self (x+len) t)) bound
  · rw [norm_zero]
    exact mul_nonneg (by linarith only [cz]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem completeBound {m : ℕ} (χ : Character m) (x len y t P : ℕ) (tp : 0<t) (pp : 0<P)
    (J : Finset ℕ) (w : ℕ→ℝ) (band : J⊆Ioc P (2*P))
    (parents : ∀p∈J,p.Prime ∧ y<p) (weights : ∀p∈J,0≤w p ∧ w p≤1)
    {α C : ℝ} (az : 0≤α) (cz : 0≤C)
    (bound : ∀n : ℕ,‖interval χ y 0 n‖≤C*(n:ℝ)^α) :
    ‖∑n∈multiples (x+1) len t,(ScalarPopulations.marked y J w n:ℂ)*χ ((n/t:ℕ):ZMod m)‖≤
      (2*C*((x+len:ℕ):ℝ)^α)*max 1 ((P:ℝ)^(1-α)) := by
  let X : ℝ := x+len
  let K := 2*C*X^α
  have xn : 0≤X := by dsimp [X];positivity
  have kn : 0≤K := mul_nonneg (by linarith only [cz]) (Real.rpow_nonneg xn _)
  have Pp : (0:ℝ)<P := by exact_mod_cast pp
  have Xeq : ((x+len:ℕ):ℝ)=X := Nat.cast_add x len
  rw [Xeq,completeBand χ x len y t tp J w parents]
  change ‖_‖≤K*_
  split
  · let E := 2*C*(X/(P:ℝ))^α
    have ez : 0≤E := mul_nonneg (by linarith only [cz]) (Real.rpow_nonneg (div_nonneg xn Pp.le) _)
    have per (p) (hp : p∈J) : ‖(w p:ℂ)*χ p*interval χ y (x/t/p) ((x+len)/t/p)‖≤E := by
      have pge : (P:ℝ)≤p := by exact_mod_cast (mem_Ioc.mp (band hp)).1.le
      have floors : (((x+len)/t/p:ℕ):ℝ)≤X/P := calc
        _ ≤ (((x+len)/t:ℕ):ℝ)/(p:ℝ) := Nat.cast_div_le
        _ ≤ X/P := div_le_div₀ xn ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans_eq Xeq) Pp pge
      have int := intervalLimit χ y (x/t/p) ((x+len)/t/p)
        (Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_add_right x len))) az cz floors bound
      have coef := mul_le_mul (weights p hp).2 (DirichletCharacter.norm_le_one χ p)
        (norm_nonneg _) zero_le_one
      rw [one_mul] at coef
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (weights p hp).1]
      exact (mul_le_mul_of_nonneg_right coef (norm_nonneg _)).trans (by simpa only [one_mul] using int)
    have many : (J.card:ℝ)≤P := by
      have sz := card_le_card band
      rw [Nat.card_Ioc] at sz
      exact_mod_cast (show J.card≤P by omega)
    apply (norm_sum_le _ _).trans ((sum_le_sum per).trans _)
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right many ez).trans
    have eq : (P:ℝ)*E=K*(P:ℝ)^(1-α) := by
      dsimp only [E,K];rw [Real.div_rpow xn Pp.le,Real.rpow_sub Pp,Real.rpow_one];ring
    rw [eq];exact mul_le_mul_of_nonneg_left (le_max_right _ _) kn
  · have int := intervalLimit χ y (x/t) ((x+len)/t) (Nat.div_le_div_right (Nat.le_add_right x len))
      az cz ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans_eq Xeq) bound
    have wgt := ScalarPopulations.markedUnit y J w t parents weights
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg wgt.1]
    apply (mul_le_mul_of_nonneg_right wgt.2 (norm_nonneg _)).trans
    rw [one_mul]
    apply int.trans
    exact (mul_one K).symm.le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) kn)

theorem dividedPrefix {y m t : ℕ} (mp : 0<m) (dt : t∣m) (tp : 0<t)
    {α ε C : ℝ} (cz : 0≤C) (ez : 0≤ε) (bound : PrefixBound y α ε C)
    (χ : Character (m/t)) (nonprincipal : χ≠1) (n : ℕ) :
    ‖interval χ y 0 n‖≤(C*(m:ℝ)^ε)*(n:ℝ)^α := by
  have small := bound (m/t) (Nat.div_pos (Nat.le_of_dvd mp dt) tp) χ nonprincipal n
  have relative := Real.rpow_le_rpow (Nat.cast_nonneg (m/t)) ((show ((m/t:ℕ):ℝ)≤m by exact_mod_cast Nat.div_le_self m t)) ez
  exact small.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left relative cz)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem ordinaryPhase (x len m a y : ℕ) (mp : 0<m) {α ε C : ℝ}
    (az : 0≤α) (ez : 0≤ε) (cz : 0≤C) (bound : PrefixBound y α ε C) :
    let P := ProgressionSieve.progression (x+1) len m a
    let S := PhasePooling.pool (x+1) len m (a.gcd m)
    let φ : ℝ := (m/(a.gcd m)).totient
    |(∑n∈P,ScalarPopulations.ordinary y n)-(∑n∈S,ScalarPopulations.ordinary y n)/φ|≤
      2*(C*(m:ℝ)^ε)*((x+len:ℕ):ℝ)^α := by
  dsimp only
  apply phaseError (x+1) len m a mp (ScalarPopulations.ordinary y) (by positivity)
  intro χ nc
  exact ordinaryBound χ x len y _ (Nat.gcd_pos_of_pos_right a mp) az (by positivity)
    (dividedPrefix mp (Nat.gcd_dvd_right a m) (Nat.gcd_pos_of_pos_right a mp) cz ez bound χ nc)

theorem weightedPhase (x len m a y P₀ : ℕ) (mp : 0<m) (pp : 0<P₀)
    (J : Finset ℕ) (w : ℕ→ℝ) (band : J⊆Ioc P₀ (2*P₀))
    (parents : ∀p∈J,p.Prime ∧ y<p) (weights : ∀p∈J,0≤w p ∧ w p≤1)
    {α ε C : ℝ} (az : 0≤α) (ez : 0≤ε) (cz : 0≤C) (bound : PrefixBound y α ε C) :
    let P := ProgressionSieve.progression (x+1) len m a
    let S := PhasePooling.pool (x+1) len m (a.gcd m)
    let φ : ℝ := (m/(a.gcd m)).totient
    |(∑n∈P,ScalarPopulations.marked y J w n)-(∑n∈S,ScalarPopulations.marked y J w n)/φ|≤
      (2*(C*(m:ℝ)^ε)*((x+len:ℕ):ℝ)^α)*max 1 ((P₀:ℝ)^(1-α)) := by
  dsimp only
  apply phaseError (x+1) len m a mp (ScalarPopulations.marked y J w) (by positivity)
  intro χ nc
  exact completeBound χ x len y _ P₀ (Nat.gcd_pos_of_pos_right a mp) pp J w band parents weights
    az (by positivity) (dividedPrefix mp (Nat.gcd_dvd_right a m) (Nat.gcd_pos_of_pos_right a mp) cz ez bound χ nc)

end SmoothPhaseBounds
#print axioms SmoothPhaseBounds.ordinaryPhase
#print axioms SmoothPhaseBounds.weightedPhase
