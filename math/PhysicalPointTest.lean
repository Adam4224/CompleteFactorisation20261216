module

public import CompleteBandMoment

@[expose] public section

/-! Astra 6.2. Uniform second moment of the pooled arithmetic profile
for either of the two tests printed in the factorization algorithm. -/
noncomputable section
namespace PhysicalPointTest
open Finset Filter Real FixedContentBand RetainedScalarCharge
open DividedUnitContent ContentProjection ScalarContentBounds FibreMomentPrice
open scoped BigOperators Classical Topology

inductive Request (e : ℕ)
  | ordinary
  | band (P : ℕ) (ω : ℝ) (w : ℕ→ℝ) (above : 2^e≤P) (pos : 0<ω)
      (weights : ∀p∈CompleteBandMoment.band P,ω≤w p ∧ w p≤1)

def test {e : ℕ} (o : Request e) : PhysicalSignedPhase.Test (2^e) :=
  match o with
  | .ordinary => .ordinary
  | .band P ω w above pos wt => .band P (CompleteBandMoment.band P) w
      ((pow_pos (by decide : (0:ℕ)<2) e).trans_le above) (filter_subset _ _)
      (fun p pj => ⟨(mem_filter.mp pj).2,above.trans_lt (mem_Ioc.mp (mem_filter.mp pj).1).1⟩)
      (fun p pj => ⟨pos.le.trans (wt p pj).1,(wt p pj).2⟩)

def ref {e : ℕ} (o : Request e) (x h : ℕ) : ℝ :=
  match o with
  | .ordinary => dens e x 1
  | .band P _ w _ _ _ => reference (CompleteBandMoment.allowed P h) w (dens e x)

def eligible {e : ℕ} (o : Request e) (v γ : ℝ) (P₀ d x len h K : ℕ) : Prop :=
  match o with
  | .ordinary => ∀t∈K.divisors,Sizes v γ e x len (cofactorModulus h K t) 1 t
  | .band P ω _ _ _ _ => P₀≤P ∧ log h≤(P:ℝ)/8 ∧ CompleteBandMoment.multiplier P ω≤(d:ℝ)^4 ∧
      ∀t∈K.divisors,∀p∈CompleteBandMoment.allowed P h,
        Sizes v γ e x len (cofactorModulus h K t) p (DividedMarkedCount.residual t p)

theorem refNonneg {e : ℕ} (o : Request e) (x h : ℕ) : 0≤ref o x h := by
  have dz (p : ℕ) : 0≤dens e x p := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  cases o with
  | ordinary => exact dz 1
  | band P ω w above pos wt =>
    exact referenceNonneg _ _ _ (fun p pj => mul_nonneg (pos.le.trans (wt p (mem_filter.mp pj).1).1) (dz p))

theorem uniform (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A : ℝ) :
    ∃v : ℝ,∃P₀ d₀ : ℕ,∀d≥d₀,∀(e x len h K : ℕ) (o : Request e) (γ : ℝ),
    64≤e → 0<x → 0<h → 0<K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    (K.size:ℝ)≤(d:ℝ)^4 → γ≤A/(d:ℝ) → (d:ℝ)^24≤((2^e:ℕ):ℝ) →
    eligible o v γ P₀ d x len h K →
    squareMean K (mean (cell x len h) (fun n => n.gcd K) (test o).read)≤256*(ref o x h)^2 := by
  obtain ⟨v₁,ordinary⟩ := FibreMomentPrice.ordinary rh
  obtain ⟨d₁,price⟩ := eventually_atTop.mp (PhysicalFibreMoment.priceUniform A)
  obtain ⟨v₂,P₀,d₂,band⟩ := CompleteBandMoment.bounded rh grh A
  refine ⟨max v₁ v₂,P₀,max d₁ d₂,?_⟩
  intro d old e x len h K o γ wide xp hp kp hk wd gp gs bits tilt ycut data
  cases o with
  | ordinary =>
    have b := ordinary e x len h K γ wide xp hp kp hk wd gp gs
      (fun t tv => CompleteBandMoment.smaller (le_max_left _ _) (data t tv))
    have c := price d ((le_max_left _ _).trans old) K (2^e) γ 0 kp bits gp.le tilt le_rfl (by positivity) ycut
    exact b.trans ((mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans_eq (by dsimp [ref];ring))
  | band P ω w above pos wt =>
    obtain ⟨large,sm,peak,points⟩ := data
    exact band P large d ((le_max_right _ _).trans old) e x len h K w ω γ wide xp hp kp hk wd gp gs bits tilt ycut above pos sm peak wt
      (fun t tv p pj => CompleteBandMoment.smaller (le_max_right _ _) (points t tv p pj))

end PhysicalPointTest
#print axioms PhysicalPointTest.uniform
