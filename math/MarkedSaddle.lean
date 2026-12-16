module

public import SaddleFormula

@[expose] public section

/-! Astra 6.2. The conditional expectation for a complete weighted parent
band. One original denominator is used for every parent, while its smooth
cofactor uses its own centre, density and saddle. -/
namespace MarkedSaddle
open Finset ContentProjection ScalarPopulations SmoothIntervals SmoothPatternCounts
open SmoothSieveTransfer DeterminantExceptions SaddleProducts SaddleFormula
open scoped BigOperators Classical

def width (x len p : ℕ) := (x+len)/p-x/p

theorem endPoint (x len p : ℕ) : x/p+width x len p=(x+len)/p :=
  Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right _ _))

theorem dividedSegment (y x len p a : ℕ) :
    segment y (x/p) (width x len p) a = segment y x len (p*a) := by
  simp only [ScalarPopulations.segment,endPoint,Nat.div_div_eq_div_mul]

theorem liftHit (y x len h Q s p : ℕ) (pp : 0<p) (ph : p.Coprime h) (pq : p.Coprime Q) :
    ((CellPeriods.fibre x len h Q s).filter (hit y p)).card =
      (numerator y (x/p) (width x len p) h Q s).card := by
  let F := numerator y (x/p) (width x len p) h Q s
  have equiv (j : ℕ) :
      p*j ∈ (CellPeriods.fibre x len h Q s).filter (hit y p) ↔ j∈F := by
    simp only [F,numerator,CellPeriods.fibre,cell,mem_filter,mem_Ioc,hit,
      endPoint,Nat.Coprime.gcd_mul_left_cancel _ pq,Nat.coprime_mul_iff_left,ph,true_and,
      dvd_mul_right,Nat.mul_div_cancel_left _ pp,Nat.div_lt_iff_lt_mul pp,Nat.le_div_iff_mul_le pp]
    rw [Nat.mul_comm j p]
    tauto
  have sets : (CellPeriods.fibre x len h Q s).filter (hit y p) = F.image (p*·) := by
    ext n
    constructor
    · intro hn
      have eq : p*(n/p)=n := Nat.mul_div_cancel' (mem_filter.mp hn).2.1
      exact mem_image.mpr ⟨n/p,(equiv (n/p)).mp (by rwa [eq]),eq⟩
    · rintro hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      exact (equiv j).mpr hj
  rw [sets,card_image_of_injOn]
  exact fun _ _ _ _ he => Nat.mul_left_cancel pp he

theorem scoreUnit {p y z h : ℕ} (pp : p.Prime) (above : y<p) (zy : z≤y) :
    p.Coprime (modulus z h) := pp.coprime_iff_not_dvd.mpr (fun dv => by
      have low := Nat.mem_smoothNumbers'.mp (modulusSmooth z h) p pp dv
      omega)

theorem meanSum (y x len h Q s : ℕ) (J : Finset ℕ) (w : ℕ → ℝ)
    (parents : ∀p∈J, 0<p ∧ p.Coprime h ∧ p.Coprime Q) :
    mean (cell x len h) (fun n => n.gcd Q) (marked y J w) s =
      ∑ p∈J, w p*(((numerator y (x/p) (width x len p) h Q s).card:ℝ)/
        ((CellPeriods.fibre x len h Q s).card:ℝ)) := by
  unfold mean marked
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro p hp
  rw [sumInd]
  have eq := liftHit y x len h Q s p (parents p hp).1 (parents p hp).2.1 (parents p hp).2.2
  change w p * (((CellPeriods.fibre x len h Q s).filter (hit y p)).card:ℝ)/_ = _
  rw [eq,mul_div_assoc];rfl

theorem positiveSum (y x len h Q s : ℕ) (J : Finset ℕ) (w F E : ℕ → ℝ)
    (parents : ∀p∈J, 0<p ∧ p.Coprime h ∧ p.Coprime Q) (wz : ∀p∈J,0≤w p)
    (per : ∀p∈J, |((numerator y (x/p) (width x len p) h Q s).card:ℝ)/
      ((CellPeriods.fibre x len h Q s).card:ℝ)-F p| ≤ E p) :
    |mean (cell x len h) (fun n => n.gcd Q) (marked y J w) s-∑ p∈J,w p*F p|≤∑ p∈J,w p*E p := by
  rw [meanSum _ _ _ _ _ _ _ _ parents,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p ph
  rw [← mul_sub,abs_mul,abs_of_nonneg (wz p ph)]
  exact mul_le_mul_of_nonneg_left (per p ph) (wz p ph)

set_option maxHeartbeats 800000 in
theorem bandRatio (y x len z h s U cut k : ℕ) (J : Finset ℕ) (w ρ β : ℕ → ℝ) (ε B τ γ L : ℝ)
    (hp : 0<h) (zp : 0<z) (lp : 0<len) (cp : 0<cut) (zy : z≤y)
    (sq : s∣modulus z h) (su : s≤U) (ez : 0≤ε) (bz : 0≤B)
    (tp : 0<τ) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L)
    (parent : ∀p∈J,p.Prime ∧ y<p ∧ p.Coprime h)
    (weights : ∀p∈J,0≤w p) (densities : ∀p∈J,0≤ρ p) (ex : ∀p∈J,-β p+τ≤ -1+γ) :
    let Q := modulus z h
    let E := forbidden y h Q s
    let κ p := (len:ℝ)*(ρ p/p)*(s:ℝ)^(-β p)
    let raw p (v : Finset ℕ) := ((segment y x len (p*(s*divisor v))).card:ℝ)
    let powW p (v : Finset ℕ) := ((divisor v:ℕ):ℝ)^(-β p)
    let δ := UniformPattern.error z k h U len γ L
    let η := (global h z γ L)^2*(ε+(B+1)*(cut:ℝ)^(-τ))
    let M := ∑ p∈J,(w p/p)*shape (ρ p) (β p) h y Q s
    (∀ p∈J, ∀ v∈E.powerset, divisor v≤cut → |raw p v-κ p*powW p v|≤κ p*ε*powW p v) →
    (∀ p∈J, ∀ v∈E.powerset, cut<divisor v → raw p v≤B*κ p*powW p v) →
    δ≤1/2 → |mean (cell x len h) (fun n => n.gcd Q) (marked y J w) s - M| ≤ 2*(η+δ)*M := by
  intro Q E κ raw powW δ η M short longCount small
  let A p := ((numerator y (x/p) (width x len p) h Q s).card:ℝ) / ((CellPeriods.fibre x len h Q s).card:ℝ)
  let F p := shape (ρ p/p) (β p) h y Q s
  have main (p : ℕ) : w p*F p=(w p/p)*shape (ρ p) (β p) h y Q s := by dsimp only [F,shape,corrected]; ring
  have total : M=∑ p∈J,w p*F p := (sum_congr rfl (fun p _ => main p)).symm
  have each (p) (pp : p∈J) : |A p-F p|≤2*(η+δ)*F p := by
    apply dividedRatio y x len (x/p) (width x len p) z h s U cut k (ρ p/p) (β p) ε B τ γ L
      hp zp lp cp zy sq su (div_nonneg (densities p pp) (Nat.cast_nonneg p)) ez bz tp gp gs sc (ex p pp)
    · simpa only [dividedSegment] using short p pp
    · simpa only [dividedSegment] using longCount p pp
    · exact small
  rw [meanSum y x len h Q s J w (fun p ph => ⟨(parent p ph).1.pos,(parent p ph).2.2,
    scoreUnit (parent p ph).1 (parent p ph).2.1 zy⟩),total]
  change |(∑ p∈J,w p*A p)-(∑ p∈J,w p*F p)|≤_
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p ph
  rw [← mul_sub,abs_mul,abs_of_nonneg (weights p ph)]
  exact (mul_le_mul_of_nonneg_left (each p ph) (weights p ph)).trans_eq (by ring)

end MarkedSaddle
#print axioms MarkedSaddle.liftHit
#print axioms MarkedSaddle.meanSum
#print axioms MarkedSaddle.bandRatio
