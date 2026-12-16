module

public import PositivePhaseDeviation
public import GaussianCells
public import PhysicalSignedCell
public import FibreMomentPrice

@[expose] public section

/-! Astra 6.2. In a positive product cell the oscillation multiplies its
own unweighted mean. This retains the full product of the two sparse
densities even when the cell's oscillation is much larger than that product. -/
noncomputable section
namespace PositiveGaussianCell
open Finset GaussianCells FiniteExpectation SignedPhases FibreMomentPrice
open scoped BigOperators Classical

theorem estimate (a h K k : ℕ) (kp : 0<K) (jp : 0<k) (divides : K∣k)
    (hk : h.Coprime K) (l r : Side) (f g A B : ℕ→ℝ) (u v ρ τ R δ x₀ y₀ : ℝ)
    (pr : |ρ|≤1) (tp : 0<τ) (t1 : τ≤1) (bx : |x₀|≤R) (by₀ : |y₀|≤R)
    (fz : ∀n,0≤f n) (gz : ∀n,0≤g n) :
    let t := key a h K
    let p := equalWeight _ (cellInhabited k jp l r)
    let W := fun z : Point => weight ρ τ (l.coordinate z.2.1) (r.coordinate z.2.2)
    let C := 10*R*δ/τ^2
    let ε := 2*(Real.pi*C)
    let V := 9*(Real.sqrt (squareMean K A)*Real.sqrt (squareMean K B)+u+v+u*v)
    ε≤1/2 →
    (∀j∈range k,|PhasePooling.average (l.points j) f-A (t j)|≤u ∧ |A (t j)|≤1) →
    (∀j∈range k,|PhasePooling.average (r.points j) g-B (t j)|≤v ∧ |B (t j)|≤1) →
    (∀j∈range k,∀n∈l.points j,|l.coordinate n|≤R ∧ |l.coordinate n-x₀|≤δ) →
    (∀j∈range k,∀n∈r.points j,|r.coordinate n|≤R ∧ |r.coordinate n-y₀|≤δ) →
    |p.mean (fun z => W z*(f z.2.1*g z.2.2))/p.mean W|≤3*V := by
  intro t p W C ε V small left right lc rc
  let F (z : Point) := f z.2.1*g z.2.2
  have sig : |p.mean F|≤V := by
    rw [show p.mean F=_ from cellMean _ _ _ (cellInhabited k jp l r) f g]
    have s := SignedPhases.signedCell a h K k kp jp divides hk l.start l.length l.step r.start r.length r.step
      l.positive r.positive l.wide r.wide l.phase r.phase f g A B u v 1 1 left right
    simpa only [V,squareMean,Side.points,mul_one,one_mul] using s
  have val : ∀z,0≤F z := fun z => mul_nonneg (fz _) (gz _)
  have pos := p.mean_nonneg (fun i _ => val i)
  have vz := (abs_nonneg (p.mean F)).trans sig
  have absmean : p.mean (fun z => |F z|)≤V := by
    simpa only [abs_of_nonneg (val _),abs_of_nonneg pos] using sig
  have close (z : Point) (hz : z∈p.support) :
      |Q ρ τ (l.coordinate z.2.1) (r.coordinate z.2.2)-Q ρ τ x₀ y₀|≤C := by
    have mem := mem_sigma.mp hz
    obtain ⟨lh,rh⟩ := mem_product.mp mem.2
    obtain ⟨lb,ld⟩ := lc z.1 mem.1 z.2.1 lh
    obtain ⟨rb,rd⟩ := rc z.1 mem.1 z.2.2 rh
    exact oscillation _ _ _ _ _ _ _ _ pr tp t1 lb rb bx by₀ ld rd
  obtain ⟨z,hz⟩ := cellInhabited k jp l r
  have cz := (abs_nonneg _).trans (close z hz)
  have ez : 0≤ε := mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le cz)
  have limit : Real.pi*C≤1 := by change 2*(Real.pi*C)≤1/2 at small;linarith only [small]
  have small' : ε<1 := small.trans_lt (by norm_num)
  have d := tiltedMean p F W (g₀:=weight ρ τ x₀ y₀) (Real.exp_pos _) ez small' sig absmean
    (fun z hz => weightClose (close z hz) limit)
  exact d.trans ((div_le_iff₀ (sub_pos.mpr small')).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right small vz]))

end PositiveGaussianCell
#print axioms PositiveGaussianCell.estimate
