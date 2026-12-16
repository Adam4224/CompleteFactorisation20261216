module

public import PhysicalScalarClipping

@[expose] public section

/-! Astra 6.2. Ordinary RH gives an explicit clipping test on the actual
scalar score mean, with a separate term for every marked parent. -/
noncomputable section
namespace PhysicalClippingSource
open Finset Real Filter TiltedPrimeBand TiltedLimits PhysicalScalarClipping PhysicalSignedPhase
open SmoothRatios DeterminantExceptions SaddleFormula ContentProjection PhysicalSmoothProjection
open scoped Classical Topology BigOperators

theorem ordinary (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len z h s U k ν : ℕ) (γ A : ℝ),
      64≤e → 0<x → 0<len → 0<z → 0<h → s∣modulus z h → s≤U →
      let y : ℕ := 2^e
      let Y := Real.log y
      let r := (len:ℝ)/x
      let ρ := PhysicalSmoothProjection.density y x
      let β := saddle e (Real.log x)
      let c := corrected ρ β h y
      let V := shape ρ β h y (modulus z h) s
      let δ := UniformPattern.error z k h U len γ A
      let raw := 2*(ShortFormula.error h z ν β (PhysicalSmoothWindow.precision u) γ A+δ)*V
      let E := raw+c*(2*exponent β s+eulerLoss β z)
      let f : Test y := .ordinary
      z≤y → u*Y=Real.log x → u≤Y → Y≤u^4 → Real.exp (-(eta u))≤r → r≤1/u →
      Real.log ((s*max (z^ν) y:ℕ):ℝ)≤Y*(L u)^5 → 0<γ → γ≤1/2 → γ*Real.log (2*(z:ℝ))≤A →
      -β≤ -1+γ → δ≤1/2 → β≤1 → exponent β z≤1 → exponent β s≤1 →
      |proxy f x len h z U c s-c|≤E ∧ (E≤c → proxy f x len h z U c s=
        mean (cell x len h) (fun n => n.gcd (modulus z h)) f.read s) := by
  filter_upwards [PhysicalSmoothProjection.ordinary rh] with u source
  intro e x len z h s U k ν γ A wide xp lp zp hp sq su y Y r ρ β c V δ raw E f zy eq uy yu r0 r1 cut gp gs sc ex tiny bo zz ss
  have rz : 0≤ρ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bp : 0<β := by linarith only [gs,ex]
  have first := source e x len z h s U k ν γ A wide xp lp zp hp sq su zy eq uy yu r0 r1 cut gp gs sc ex tiny
  have second := shapeError y h z s ρ β zp sq rz bp bo zz ss
  apply unclip f x len h z U s (correctedNonneg _ _ _ _ rz bp) su
  exact (abs_sub_le _ V _).trans (add_le_add first second.1)

set_option maxHeartbeats 800000 in
theorem marked (rh : RiemannHypothesis) :
    ∃T : ℝ,0<T ∧ ∀(e x len z h s U k ν P : ℕ) (J : Finset ℕ) (w : ℕ→ℝ) (γ A : ℝ)
      (pp : 0<P) (subset : J⊆Ioc P (2*P)) (pr : ∀p∈J,p.Prime ∧ 2^e<p)
      (w01 : ∀p∈J,0≤w p ∧ w p≤1),
      64≤e → 0<x → 0<len → 0<z → 0<h → s∣modulus z h → s≤U →
      let y : ℕ := 2^e
      let Y := Real.log y
      let X (p : ℕ) := (x:ℝ)/p
      let v p := Real.log (X p)/Y
      let r := (len:ℝ)/x
      let ρ p := PhysicalSmoothProjection.density y (X p)
      let β p := saddle e (Real.log (X p))
      let c p := corrected (ρ p) (β p) h y
      let C := ∑p∈J,(w p/p)*c p
      let V p := shape (ρ p) (β p) h y (modulus z h) s
      let δ := UniformPattern.error z k h U len γ A
      let ε := bandPrecision J v
      let raw := ∑p∈J,2*(ShortFormula.error h z ν (β p) ε γ A+δ)*((w p/p)*V p)
      let E := raw+∑p∈J,(w p/p)*(c p*(2*exponent (β p) s+eulerLoss (β p) z))
      let f : Test y := .band P J w pp subset pr w01
      z≤y → 0<γ → γ≤1/2 → γ*Real.log (2*(z:ℝ))≤A → δ≤1/2 →
      (∀p∈J,p.Coprime h ∧ T≤v p ∧ v p≤Y ∧ Y≤(v p)^4 ∧ Real.exp (-(eta (v p)))≤r ∧ r≤1/(v p) ∧
        Real.log ((s*max (z^ν) y:ℕ):ℝ)≤Y*(L (v p))^5 ∧ -β p≤ -1+γ ∧ β p≤1 ∧
        exponent (β p) z≤1 ∧ exponent (β p) s≤1) →
      |proxy f x len h z U C s-C|≤E ∧ (E≤C → proxy f x len h z U C s=
        mean (cell x len h) (fun n => n.gcd (modulus z h)) f.read s) := by
  obtain ⟨T,tp,source⟩ := PhysicalSmoothProjection.marked rh
  refine ⟨T,tp,?_⟩
  intro e x len z h s U k ν P J w γ A pp subset pr w01 wide xp lp zp hp sq su y Y X v r ρ β c C V δ ε raw E f zy gp gs sc tiny par
  have data (p) (ph : p∈J) := par p ph
  have rz (p) : 0≤ρ p := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have wz (p) (ph : p∈J) : 0≤w p/p := div_nonneg (w01 p ph).1 (Nat.cast_nonneg _)
  have ex (p) (ph : p∈J) : -β p≤ -1+γ := (data p ph).2.2.2.2.2.2.2.1
  have bp (p) (ph : p∈J) : 0<β p := by linarith only [ex p ph,gs]
  have cz : 0≤C := sum_nonneg (fun p ph => mul_nonneg (wz p ph) (correctedNonneg _ _ _ _ (rz p) (bp p ph)))
  have val := source e x len z h s U k ν J w γ A wide xp lp zp hp sq su zy gp gs sc tiny (fun p ph => by
    obtain ⟨cop,vt,vy,yv,r0,r1,cut,b,_,_,_⟩ := data p ph
    exact ⟨(pr p ph).1,(pr p ph).2,cop,(w01 p ph).1,vt,vy,yv,r0,r1,cut,b⟩)
  apply unclip f x len h z U s cz su
  apply bandError J (fun p => w p/p) V c _ wz _ val
  intro p ph
  obtain ⟨_,_,_,_,_,_,_,_,bo,zz,ss⟩ := data p ph
  exact (shapeError y h z s (ρ p) (β p) zp sq (rz p) (bp p ph) bo zz ss).1

end PhysicalClippingSource
#print axioms PhysicalClippingSource.ordinary
#print axioms PhysicalClippingSource.marked
