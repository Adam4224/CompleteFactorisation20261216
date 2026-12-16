module

public import SignedScoreRate
public import AllAnglePointCount
public import PositiveRetainedRectangle

@[expose] public section

/-! Astra 6.2. Equation (15) for the actual clipped ordinary or complete
band score on an integer window. The full-content bound, all score
numerators and the growing-order clipping estimates are derived. -/
noncomputable section
namespace SignedEnergyOnCell
open Finset Filter Real FixedContentBand PhysicalPointTest SignedPhysicalScore
open PhysicalSignedPhase PhysicalArithmeticRectangle PhysicalPhaseBudget SignedCellTransport
open PositiveRetainedRectangle ContentProjection ScaleUnitSieve PhysicalDeterminantPrices
open TiltedPrimeBand TiltedLimits DeterminantExceptions
open scoped BigOperators Classical Topology

def value {e : ℕ} (o : Request e) (x len h K z U : ℕ) :=
  (∑t∈K.divisors,((K/t).totient:ℝ)*(mean (cell x len h) (fun n => n.gcd K)
    (residual (test o) x len h z U (correctedRef o h x)) t)^2)/(K:ℝ)

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A J : ℝ) (az : 0≤A) (jz : 0≤J) :
    ∃v T : ℝ,∃P₀ : ℕ,∀ᶠ u : ℝ in atTop,∀(k h K e : ℕ) (w : Window k) (c : Cell w h K e)
    (z U t₀ ko ν : ℕ) (G γ a κ : ℝ),let o := c.ask;let y : ℕ := 2^e;let x := c.x
    let C := correctedRef o h x;let M := AllAnglePointCount.cap o h K x G γ
    let Lc := 1+A*J*(L u)^5
    0<k → 0<h → 0<K → 64≤e → 0<z → z≤y → 0<t₀ → 0<U →
    4*(w.len:ℝ)≤x → 2*(x:ℝ)*(y:ℝ)*(K:ℝ)/w.len≤G → AllAnglePointCount.ready o v P₀ h K x w.len G γ →
    u^10≤(z:ℝ) → log (2*(z:ℝ))≤(L u)^5 → (h.size:ℝ)≤u^4 → (L u)^2≤(ko:ℝ) → (L u)^2≤(ν:ℝ) →
    (1+(z:ℝ))^(ko+1)*((h:ℝ)*U/w.len)≤1/u →
    0<tau z → tau z≤1/2 → tau z*log (2*(z:ℝ))≤1 →
    UniformPattern.error z ko h U w.len (tau z) 1≤1/2 →
    (∀p∈parents o h,Scale T (tau z) e x w.len z ν U p ∧
      u≤ index e x p ∧ index e x p≤2*u ∧ 1/2≤beta e x p ∧ beta e x p≤1 ∧ 1-beta e x p≤A/u) →
    log t₀≤J*(L u)^16 → log U≤J*u*(L u)^5 → exp (-κ)≤C →
    1/(z:ℝ)≤exp (-a) → (h:ℝ)/w.len≤exp (-a) →
    (∀s : ℕ,∀r : ℝ,(s=t₀ ∧ r=a+2*Lc) ∨ (s=U ∧ r=a+2*κ) →
      r+log 4+SmoothEuler.tiltConstant 1*log (1+1/tau z)≤tau z*log s ∧
      (s:ℝ)*z*((h:ℝ)/w.len)≤exp (-r)/4) →
    value o x w.len h K z U≤(128*(K.primeFactors.card:ℝ)*(M+2*C)^2+16*C^2)*exp (-a) := by
  obtain ⟨v,P₀,full⟩ := AllAnglePointCount.bounded rh grh
  obtain ⟨T,_,src⟩ := SignedPhysicalScore.fromRH rh
  obtain ⟨B,j,_bp,small⟩ := SignedScoreRate.coefficient
  refine ⟨v,T,P₀,?_⟩
  filter_upwards [small,SignedScoreRate.cutoffs A J az jz,polylog (4*B) j (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (8:ℝ)] with u score cutoffs budget u8
  intro k h K e w c z U t₀ ko ν G γ a κ o y x C M Lc kp hp Kp wide zp zy tpos Up fits upper ready zl zh bits order order' edge tp th ts den par sv sU density recip mesh cuts
  have up : 0<u := by linarith only [u8]
  rw [Real.rpow_one] at budget
  have bp' : B*(L u)^j/u≤1/4 := (div_le_iff₀ up).mpr (by linarith only [budget])
  let χ' := χ o h x w.len z ko ν U (tau z) 1
  let W := rate o
  let ρ := dens e x
  let β := beta e x
  have pos (p) (pj : p∈parents o h) : 0≤W p ∧ 0≤ρ p ∧ 0<β p ∧ β p≤1 ∧ 0≤χ' p := by
    have b := (par p pj).2.2.2.1
    exact ⟨weights o _ _ pj,div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      by linarith only [b],(par p pj).2.2.2.2.1,abs_nonneg _⟩
  have range (p) (pj : p∈parents o h) := score e x h z ko ν U w.len o zl zh bits order order' edge
    (fun i hi => ⟨(par i hi).2.1,(par i hi).2.2.1⟩) p pj (par p pj).2.2.2.1
  have clips (p) (pj : p∈parents o h) := cutoffs t₀ U (β p) (χ' p) tpos Up (pos p pj).2.2.2.2
    ((range p pj).trans bp') (pos p pj).2.2.2.1 (par p pj).2.2.2.2.2 sv sU
  have actualC : 0≤C := sum_nonneg (fun p pj => mul_nonneg (pos p pj).1
    (PhysicalScalarClipping.correctedNonneg _ _ _ _ (pos p pj).2.1 (pos p pj).2.2.1))
  have hk : K∣k := ⟨c.b,c.split⟩
  have long := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (Nat.le_of_dvd kp hk))).trans (c.step ▸ w.wide)
  have lenpos := (Nat.mul_pos (by decide : (0:ℕ)<2) (Nat.mul_pos hp Kp)).trans_le long
  have actualFull := full e x w.len h K x o G γ wide hp Kp c.cop long c.positive fits upper ready
  have mz : 0≤M := (PhysicalPhaseBudget.positive (CellPeriods.fibre x w.len h K 0) _ (fun n => ((test o).unit n).1)).trans (actualFull 0)
  let b : Bounds w h K y := ⟨x,c.start,c.step,c.b,c.split,c.cop,c.supported,c.unit,z,U,ko,test o,C,M,actualC,mz,
    tau z,1,tp,th,ts,actualFull⟩
  have s := PhysicalDeterminantPrices.physical b (parents o h) W ρ β χ' t₀ (G:=Lc) (a:=a) (κ:=κ) kp Kp hp zp Up tpos
    (exp_pos _).le pos rfl (fun p pj => (clips p pj).1) (fun p pj => (clips p pj).2) le_rfl density recip mesh cuts
  exact s (src _ _ _ _ _ _ _ _ o _ _ wide c.positive lenpos zp hp zy tp th ts den (fun p pj => (par p pj).1))

end SignedEnergyOnCell
#print axioms SignedEnergyOnCell.actual
