module

public import PatternTail

@[expose] public section

/-! Astra 6.2. The determinant-content estimate for actual integer intervals.
The two density bounds in the statement are for the smooth or weighted test
on the indicated fibres. The probability and projection bounds are derived. -/
namespace DeterminantTransfer
open Finset ContentProjection DeterminantExceptions
open scoped BigOperators

noncomputable def tail (u z h len : ℕ) (τ L : ℝ) : ℝ :=
  2*((u:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant L) + (u:ℝ)*z*((h:ℝ)/len))

theorem clippingEnergy {Ω : Type*} (s : Finset Ω) (S : Ω → ℕ) (d : ℕ → ℝ)
    (v : ℕ) (c R : ℝ) (hc : 0≤c) (nonnegative : ∀ n ∈ s, 0≤d (S n))
    (small : ∀ n ∈ s, S n≤v → d (S n)≤2*c)
    (bound : ∀ n ∈ s, d (S n)≤R) :
    ∑ n ∈ s, (d (S n)-min (d (S n)) (2*c))^2 ≤
      R^2*(s.filter (fun n => v < S n)).card := by
  classical
  rw [← sumInd]
  apply sum_le_sum
  intro n hn
  by_cases h : v < S n
  · rw [if_pos h]
    have pos : 0≤min (d (S n)) (2*c) := le_min (nonnegative n hn) (by linarith)
    apply pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _)) _ 2
    linarith [bound n hn]
  · rw [if_neg h,min_eq_left (small n hn (Nat.le_of_not_gt h)),sub_self]; norm_num

theorem cellPos (x len h : ℕ) (hp : 0<h) (wide : 2*h≤len) :
    0 < ((cell x len h).card:ℝ) := by
  have a := (CellPeriods.unitFrequency x len h hp).1
  have b := Nat.mul_le_mul_right h.totient wide
  have c := Nat.mul_pos hp (Nat.totient_pos.mpr hp)
  have hz : 0 < (cell x len h).card := by
    by_contra! z
    have z' : (cell x len h).card = 0 := by omega
    rw [z',Nat.mul_zero] at a
    nlinarith only [a,b,c]
  exact_mod_cast hz

/-- Explicit inequality (8), with the cell's period frequencies on the left.
The common small-content modulus, clipped conditional mean, disagreement,
and both absolute tails are all formed from the physical interval. -/
theorem periodEnergy (x len h K z U v : ℕ) (f : ℕ → ℝ) (M c R τ L : ℝ)
    (hp : 0<h) (kp : 0<K) (zp : 0<z) (up : 0<U) (vp : 0<v)
    (hk : h.Coprime K) (wide : 2*(h*K) ≤ len)
    (ht : 0<τ) (ts : τ≤1/2) (scale : τ*Real.log (2*(z:ℝ))≤L)
    (hc : 0≤c) (hM : 0≤M)
    (hf : ∀ n ∈ cell x len h, 0≤f n ∧ f n≤1)
    (full : ∀ t, mean (cell x len h) (fun n => n.gcd K) f t≤M) :
    let s := cell x len h
    let Q := modulus z h
    let S := fun n : ℕ => n.gcd Q
    let d := mean s S (fun n => if S n≤U then f n else 0)
    let A := mean s (fun n => n.gcd K) (fun n => f n-min (d (S n)) (2*c))
    (∀ n ∈ s, S n≤v → d (S n)≤2*c) →
    (∀ n ∈ s, d (S n)≤R*c) →
    (∑ t ∈ K.divisors, ((K/t).totient:ℝ)*(A t)^2)/(K:ℝ) ≤
      32*(M+2*c)^2*(2*(K.primeFactors.card:ℝ)*((1:ℝ)/z+(h:ℝ)/len)) +
        8*(R*c)^2*tail v z h len τ L + 8*tail U z h len τ L := by
  classical
  intro s Q S d A typical raw
  have basic : 2*h≤len :=
    (Nat.mul_le_mul_left 2 (by simpa using Nat.mul_le_mul_left h kp)).trans wide
  have sp : 0<(s.card:ℝ) := cellPos x len h hp basic
  have kp' : 0<(K:ℝ) := by exact_mod_cast kp
  have dn (n) (_hn : n∈s) : 0≤d (S n) := by
    change 0≤mean s S (fun n => if S n≤U then f n else 0) (S n)
    calc
      0 = mean s S (fun _ => 0) (S n) := (meanZero s S (S n)).symm
      _ ≤ _ := meanMono s S _ _ (fun m hm => by
        by_cases e : S m≤U <;> simp [e,(hf m hm).1]) _
  have clip := clippingEnergy s S d v c (R*c) hc dn typical raw
  let bad := (s.filter (fun n => n.gcd K ≠ (n.gcd K).gcd Q)).card
  let rare := fun u => (s.filter (fun n => u<S n)).card
  let disc := 2*(K.primeFactors.card:ℝ)*((1:ℝ)/z+(h:ℝ)/len)
  have hb : (bad:ℝ) ≤ disc*s.card := (div_le_iff₀ sp).mp
    (disagreementLaw x len h K z kp hp zp hk basic)
  have hr (u) (hu : 0<u) : (rare u:ℝ)≤tail u z h len τ L*s.card :=
    (div_le_iff₀ sp).mp (PatternTail.explicitPhysicalTail x len h z u hp basic hu ht ts scale)
  have bscaled := mul_le_mul_of_nonneg_left hb (by positivity : 0≤8*(M+2*c)^2)
  have rscaled := mul_le_mul_of_nonneg_left (hr v vp) (sq_nonneg (R*c))
  have e := cellEnergy x len h Q K U f M c hc hM hf full
  change (∑ n∈s,(A (n.gcd K))^2) ≤ 8*(M+2*c)^2*bad +
    2*(∑ n∈s,(d (S n) - min (d (S n)) (2*c))^2)+2*(rare U) at e
  change _ ≤ (R*c)^2*(rare v) at clip
  let F := 8*(M+2*c)^2*disc + 2*(R*c)^2*tail v z h len τ L + 2*tail U z h len τ L
  have physical : (∑ n∈s,(A (n.gcd K))^2) ≤ F*s.card := by
    dsimp only [F]
    nlinarith only [e,clip,bscaled,rscaled,hr U up]
  have period := CellPeriods.physicalToPeriod x len hp kp hk wide A
  apply (div_le_iff₀ kp').mpr
  apply (le_of_mul_le_mul_left (a := (s.card:ℝ)) _ sp)
  calc
    _ ≤ _ := period
    _ ≤ 4*(K:ℝ)*(F*s.card) := mul_le_mul_of_nonneg_left physical (by positivity)
    _ = _ := by dsimp only [F,disc]; ring

end DeterminantTransfer
#print axioms DeterminantTransfer.clippingEnergy
#print axioms DeterminantTransfer.periodEnergy
