module

public import PhysicalArithmeticRectangle
public import PhysicalClippingSource

@[expose] public section

/-! Astra 6.2. The determinant profile energy of the actual clipped test
from the scalar sieve shapes. Only upper shape estimates enter the clipping loss. -/
noncomputable section
namespace PhysicalScoreEnergy
open Finset PhysicalArithmeticRectangle PhysicalScalarClipping PhysicalSignedPhase ContentProjection
open DeterminantExceptions SaddleFormula SignedCellTransport
open scoped BigOperators Classical

theorem upper {ι : Type*} (J : Finset ι) (w ρ β χ : ι→ℝ) (y h Q s v : ℕ) (sv : s≤v) {D R : ℝ}
    (hyp : ∀i∈J,0≤w i ∧ 0≤ρ i ∧ 0<β i ∧ β i≤1 ∧ 0≤χ i)
    (largest : ∀i∈J,(1+χ i)*(v:ℝ)^(1-β i)≤R) :
    let V i := shape (ρ i) (β i) h y Q s
    let C := ∑i∈J,w i*corrected (ρ i) (β i) h y
    |D-∑i∈J,w i*V i|≤∑i∈J,χ i*(w i*V i) → D≤R*C := by
  intro V C raw
  have first := (abs_le.mp raw).2
  have point (i) (ph : i∈J) : w i*V i+χ i*(w i*V i)≤R*(w i*corrected (ρ i) (β i) h y) := by
    obtain ⟨wz,rz,bp,bo,cz⟩ := hyp i ph
    let c := corrected (ρ i) (β i) h y
    have cp : 0≤c := correctedNonneg (ρ i) (β i) h y rz bp
    have top : V i≤c*(s:ℝ)^(1-β i) := SaddleEulerCorrection.shapeUpper _ _ _ cp bp bo (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have mv := Real.rpow_le_rpow (Nat.cast_nonneg s) (Nat.cast_le.mpr sv) (sub_nonneg.mpr bo)
    have endB := (mul_le_mul_of_nonneg_left mv (show 0≤1+χ i by linarith only [cz])).trans (largest i ph)
    have a := mul_le_mul_of_nonneg_left top (mul_nonneg wz (by linarith only [cz] : 0≤1+χ i))
    have b := mul_le_mul_of_nonneg_left endB (mul_nonneg wz cp)
    change _ ≤ R*(w i*c)
    nlinarith only [a,b]
  have b := sum_le_sum point
  rw [sum_add_distrib,←mul_sum] at b
  change _≤R*∑i∈J,w i*corrected (ρ i) (β i) h y
  linarith only [first,b]

theorem fromSieve {k h K y : ℕ} {w : Window k} (b : Bounds w h K y)
    {ι : Type*} (J : Finset ι) (weight ρ β χ : ι→ℝ) (v : ℕ) {R : ℝ}
    (kp : 0<k) (Kp : 0<K) (hp : 0<h) (zp : 0<b.z) (up : 0<b.U) (vp : 0<v) (Rz : 0≤R)
    (positive : ∀i∈J,0≤weight i ∧ 0≤ρ i ∧ 0<β i ∧ β i≤1 ∧ 0≤χ i)
    (ref : b.c=∑i∈J,weight i*corrected (ρ i) (β i) h y)
    (small : ∀i∈J,(1+χ i)*(v:ℝ)^(1-β i)≤2)
    (large : ∀i∈J,(1+χ i)*(b.U:ℝ)^(1-β i)≤R) :
    let Q := modulus b.z h
    let D s := mean (cell b.x w.len h) (fun n => n.gcd Q) b.o.read s
    (∀s,s∣Q → s≤b.U →
      let V i := shape (ρ i) (β i) h y Q s
      |D s-∑i∈J,weight i*V i|≤∑i∈J,χ i*(weight i*V i)) →
    b.energy≤32*(b.M+2*b.c)^2*(2*(K.primeFactors.card:ℝ)*((1:ℝ)/b.z+(h:ℝ)/w.len))+
      8*(R*b.c)^2*DeterminantTransfer.tail v b.z h w.len b.τ b.L+8*DeterminantTransfer.tail b.U b.z h w.len b.τ b.L := by
  intro Q D source
  have dvd : K∣k := ⟨b.b,b.split⟩
  have wide : 2*(h*K)≤w.len := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (Nat.le_of_dvd kp dvd))).trans (b.step ▸ w.wide)
  let S (n : ℕ) := n.gcd Q
  let d := mean (cell b.x w.len h) S (fun n => if S n≤b.U then b.o.read n else 0)
  have value (s : ℕ) : d s=if s≤b.U then D s else 0 := retained _ _ _ _ _ _ _
  have cap (V : ℕ) (c : ℝ) (cz : 0≤c) (bound : ∀i∈J,(1+χ i)*(V:ℝ)^(1-β i)≤c) (n : ℕ) (vsize : S n≤V) : d (S n)≤c*b.c := by
    rw [value];split
    · rename_i within
      rw [ref];exact upper J weight ρ β χ y h Q (S n) V vsize positive bound (source _ (Nat.gcd_dvd_right _ _) within)
    · exact mul_nonneg cz b.cz
  have ordinary := DeterminantTransfer.periodEnergy b.x w.len h K b.z b.U v b.o.read b.M b.c R b.τ b.L
    hp Kp zp up vp b.cop wide b.tp b.ts b.scale b.cz b.Mz (fun n _ => b.o.unit n) b.full
    (fun n _ hg => cap v 2 (by norm_num) small n hg) (fun n _ => by
      by_cases yes : S n≤b.U
      · exact cap b.U R Rz large n yes
      · change d (S n)≤_;rw [value,if_neg yes];exact mul_nonneg Rz b.cz)
  have eq (n : ℕ) : min (d (S n)) (2*b.c)=proxy b.o b.x w.len h b.z b.U b.c (S n) := by rw [value];rfl
  change (∑t∈K.divisors,((K/t).totient:ℝ)*(mean (cell b.x w.len h) (fun n => n.gcd K)
    (fun n => b.o.read n-min (d (S n)) (2*b.c)) t)^2)/(K:ℝ)≤_ at ordinary
  simp_rw [eq] at ordinary
  exact ordinary

end PhysicalScoreEnergy
#print axioms PhysicalScoreEnergy.fromSieve
