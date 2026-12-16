module

public import ShortFormula

@[expose] public section

/-! Astra 6.2. Ordinary and marked physical conditional means from
moderate divided counts. Parent saddles and errors may all be distinct. -/
namespace ShortBand
open Finset Real ScalarPopulations ContentProjection MarkedSaddle SaddleFormula
open SmoothPatternCounts DeterminantExceptions
open scoped BigOperators Classical

theorem ordinary (y x len z h s U k ν : ℕ) (ρ β ε γ L : ℝ)
    (hp : 0<h) (zp : 0<z) (lp : 0<len) (zy : z≤y) (sq : s∣modulus z h) (su : s≤U)
    (rz : 0≤ρ) (ez : 0≤ε) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) (ex : -β≤ -1+γ) :
    let Q := modulus z h
    let κ := (len:ℝ)*ρ*(s:ℝ)^(-β)
    let F d := ((segment y x len (s*d)).card:ℝ)
    let δ := UniformPattern.error z k h U len γ L
    (∀d : ℕ, 0<d → d≤max (z^ν) y → |F d-κ*(d:ℝ)^(-β)|≤κ*ε*(d:ℝ)^(-β)) →
    δ≤1/2 →
    |mean (cell x len h) (fun n => n.gcd Q) (ScalarPopulations.ordinary y) s-shape ρ β h y Q s| ≤
      2*(ShortFormula.error h z ν β ε γ L+δ)*shape ρ β h y Q s := by
  intro Q κ F δ short small
  rw [conditionalMean]
  exact ShortFormula.ratio y x len x len z h s U k ν ρ β ε γ L hp zp lp zy sq su rz ez gp gs sc ex short small

theorem markedBand (y x len z h s U k ν : ℕ) (J : Finset ℕ) (w ρ β : ℕ → ℝ) (ε γ L : ℝ)
    (hp : 0<h) (zp : 0<z) (lp : 0<len) (zy : z≤y) (sq : s∣modulus z h) (su : s≤U)
    (ez : 0≤ε) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L)
    (parent : ∀p∈J,p.Prime ∧ y<p ∧ p.Coprime h)
    (wz : ∀p∈J,0≤w p) (rz : ∀p∈J,0≤ρ p) (ex : ∀p∈J,-β p≤ -1+γ) :
    let Q := modulus z h
    let κ p := (len:ℝ)*(ρ p/p)*(s:ℝ)^(-β p)
    let F p d := ((segment y x len (p*(s*d))).card:ℝ)
    let δ := UniformPattern.error z k h U len γ L
    let value p := (w p/p)*shape (ρ p) (β p) h y Q s
    (∀p∈J, ∀d : ℕ, 0<d → d≤max (z^ν) y → |F p d-κ p*(d:ℝ)^(-β p)|≤κ p*ε*(d:ℝ)^(-β p)) →
    δ≤1/2 →
    |mean (cell x len h) (fun n => n.gcd Q) (marked y J w) s-∑ p∈J,value p|≤
      ∑ p∈J,2*(ShortFormula.error h z ν (β p) ε γ L+δ)*value p := by
  intro Q κ F δ value short small
  let M p := shape (ρ p/p) (β p) h y Q s
  let err p := 2*(ShortFormula.error h z ν (β p) ε γ L+δ)*M p
  have eq p : value p=w p*M p := by dsimp only [value,M,shape,corrected];ring
  have e p : 2*(ShortFormula.error h z ν (β p) ε γ L+δ)*value p=w p*err p := by rw [eq];dsimp only [err];ring
  simp_rw [e,eq]
  apply positiveSum
  · intro p ph
    exact ⟨(parent p ph).1.pos,(parent p ph).2.2,scoreUnit (parent p ph).1 (parent p ph).2.1 zy⟩
  · exact wz
  · intro p ph
    apply ShortFormula.ratio y x len (x/p) (width x len p) z h s U k ν (ρ p/p) (β p) ε γ L
      hp zp lp zy sq su (div_nonneg (rz p ph) (Nat.cast_nonneg _)) ez gp gs sc (ex p ph) _ small
    simpa only [dividedSegment] using short p ph

end ShortBand
#print axioms ShortBand.ordinary
#print axioms ShortBand.markedBand
