module

public import PhysicalSmoothProjection
public import PhysicalUnitCorrection
public import PhysicalSignedPhase

@[expose] public section

/-! Astra 6.2. The finite small-score error for the actual scalar proxy.
All positive parent weights retain their own saddle and local unit density. -/
noncomputable section
namespace PhysicalScalarClipping
open Finset Real SaddleFormula DeterminantExceptions SmoothSieveTransfer PhysicalSignedPhase
open scoped Classical BigOperators

def exponent (β : ℝ) (s : ℕ) := (1-β)*Real.log s
def eulerLoss (β : ℝ) (z : ℕ) := 4*(1-β)*(Real.log z+Real.log 4)

theorem correctedNonneg (ρ β : ℝ) (h y : ℕ) (nonneg : 0≤ρ) (bp : 0<β) :
    0≤corrected ρ β h y := by
  apply div_nonneg (mul_nonneg nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact (signedPos _ (fun p ph => Nat.prime_of_mem_primeFactors (mem_filter.mp ph).1) bp).le

theorem shapeError (y h z s : ℕ) (ρ β : ℝ) (zp : 0<z) (sq : s∣modulus z h)
    (rz : 0≤ρ) (bp : 0<β) (bo : β≤1) (small : exponent β z≤1) (short : exponent β s≤1) :
    let c := corrected ρ β h y
    let V := shape ρ β h y (modulus z h) s
    |V-c|≤c*(2*exponent β s+eulerLoss β z) ∧ V≤c*(1+2*exponent β s) := by
  intro c V
  have sp := Nat.pos_of_dvd_of_pos sq (modulusPos z h)
  have sr : 0<(s:ℝ) := Nat.cast_pos.mpr sp
  have cz := correctedNonneg ρ β h y rz bp
  let E := (modulus z h/s).primeFactors
  have sub : E⊆(z+1).primesBelow := by
    intro p ph
    have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ph
    exact Nat.mem_primesBelow.mpr ⟨Nat.mem_smoothNumbers'.mp (modulusSmooth z h) p pr (dv.trans (Nat.div_dvd_of_dvd sq)),pr⟩
  let P := signed E β/ProgressionSieve.density E
  have H := SaddleEulerCorrection.correction z zp E sub bp bo small
  have pz : 0≤P := div_nonneg (signedPos E (fun p ph => Nat.prime_of_mem_primeFactors ph) bp).le
    (PatternFrequency.densityPositive _ (fun p ph => Nat.prime_of_mem_primeFactors ph)).le
  have p1 : P≤1 := H.1
  have loss : 1-P≤eulerLoss β z := H.2
  have ez : 0≤eulerLoss β z := (sub_nonneg.mpr p1).trans loss
  let b := exponent β s
  have bz : 0≤b := mul_nonneg (sub_nonneg.mpr bo) (Real.log_natCast_nonneg _)
  have one : 1≤Real.exp b := Real.one_le_exp bz
  have up := (le_abs_self (Real.exp b-1)).trans (Real.abs_exp_sub_one_le ((abs_of_nonneg bz).le.trans short))
  rw [abs_of_nonneg bz] at up
  have eq : V=c*(Real.exp b*P) := by
    dsimp only [V,shape];rw [mul_div_assoc,Real.rpow_def_of_pos sr]
    dsimp only [b,exponent,P,c,E];ring_nf
  have lo : P≤Real.exp b*P := (one_mul P).symm.le.trans (mul_le_mul_of_nonneg_right one pz)
  have hi : Real.exp b*P≤1+2*b := (mul_le_of_le_one_right (Real.exp_pos b).le p1).trans (by linarith only [up])
  have lo' := mul_le_mul_of_nonneg_left (show 1-eulerLoss β z≤Real.exp b*P by linarith only [lo,loss]) cz
  have hi' := mul_le_mul_of_nonneg_left hi cz
  rw [eq,abs_le];refine ⟨⟨?_,?_⟩,hi'⟩
  · nlinarith only [lo',mul_nonneg cz bz]
  · nlinarith only [hi',mul_nonneg cz ez]

theorem clip {D c E : ℝ} (cz : 0≤c) (bound : |D-c|≤E) :
    |min D (2*c)-c|≤E ∧ (E≤c → min D (2*c)=D) := by
  have h := abs_le.mp bound
  refine ⟨?_,fun small => min_eq_left (by linarith only [h.2,small])⟩
  by_cases hd : D≤2*c
  · rwa [min_eq_left hd]
  · rw [min_eq_right (le_of_not_ge hd),abs_of_nonneg (by linarith only [cz] : 0≤2*c-c)]
    linarith only [h.2,lt_of_not_ge hd]

theorem unclip (o : Test y) (x len h z U s : ℕ) {c e : ℝ} (cz : 0≤c) (su : s≤U) :
    let D := ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd (modulus z h)) o.read s
    |D-c|≤e →
    |proxy o x len h z U c s-c|≤e ∧ (e≤c → proxy o x len h z U c s=D) := by
  intro D hD;rw [proxy,if_pos su];exact clip cz hD

/-- Each parent contributes its own error before summing the band. This
also covers a band with no parents or with zero total weight. -/
theorem bandError (J : Finset ℕ) (w V c err : ℕ→ℝ) {D E : ℝ}
    (wz : ∀p∈J,0≤w p) (sh : ∀p∈J,|V p-c p|≤err p)
    (hD : |D-∑p∈J,w p*V p|≤E) :
    |D-∑p∈J,w p*c p|≤E+∑p∈J,w p*err p := by
  have diff : |(∑p∈J,w p*V p)-∑p∈J,w p*c p|≤∑p∈J,w p*err p := by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p ph => ?_))
    rw [←mul_sub,abs_mul,abs_of_nonneg (wz p ph)]
    exact mul_le_mul_of_nonneg_left (sh p ph) (wz p ph)
  exact (abs_sub_le _ _ _).trans (add_le_add hD diff)

end PhysicalScalarClipping
#print axioms PhysicalScalarClipping.shapeError
#print axioms PhysicalScalarClipping.bandError
