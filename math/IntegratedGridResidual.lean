module

public import MarkedRootEnergy
public import GridPointCounts
public import RationalGridEnergy

@[expose] public section

/-! Astra 6.2. Equations (15)–(17) integrate the actual diagonal, thin and
signed far contributions before removing any rational environments. -/
noncomputable section
namespace IntegratedGridResidual
open Finset FiniteExpectation MarkedRootEnergy OriginalFieldLaw StrongConcentration RootGridPairs
open scoped BigOperators Classical
variable {E F ι α : Type*} [DecidableEq ι] [DecidableEq α]

theorem preDeletion (p : Law E) (S : Finset ι) (M L H : ι→E→ℝ) {base err : ℝ}
    (mz : ∀i∈S,∀e∈p.support,0≤M i e)
    (bound : ∀i∈S,∀e∈p.support,M i e≤L i e+|H i e|)
    (reference : ∀e∈p.support,∑i∈S,(L i e)^2≤base)
    (errors : (∑i∈S,p.mean (fun e => (H i e)^2))≤err) :
    p.mean (fun e => ∑i∈S,(M i e)^2)≤2*base+2*err := by
  have cells (i) (hi : i∈S) (e) (he : e∈p.support) :
      (M i e)^2≤2*(L i e)^2+2*(H i e)^2 := by
    have b := pow_le_pow_left₀ (mz i hi e he) (bound i hi e he) 2
    nlinarith only [b,sq_nonneg (L i e-|H i e|),sq_abs (H i e)]
  have line (e) (he : e∈p.support) := sum_le_sum (fun i hi => cells i hi e he)
  have all := p.mono line
  simp only [sum_add_distrib,←mul_sum,p.mean_add,p.mean_scale,p.mean_sum] at all
  have ref := (p.mono reference).trans_eq (p.mean_const base)
  rw [p.mean_sum] at ref ⊢
  linarith only [all,ref,errors]

theorem gridReference (J : ℕ) (L : Cell→ℝ) {u : ℝ}
    (small : ∀i∈grid J,0≤L i ∧ L i≤u) :
    (∑i∈grid J,(L i)^2)≤(J:ℝ)^2*u^2 := by
  apply (sum_le_sum (fun i hi => pow_le_pow_left₀ (small i hi).1 (small i hi).2 2)).trans_eq
  simp [grid,pow_two,mul_assoc]

theorem totalSecond (p : Law E) (M H : E→ℝ) {b e₀ : ℝ}
    (mz : ∀e∈p.support,0≤M e) (raw : ∀e∈p.support,M e≤b+|H e|)
    (energy : p.mean (fun e => (H e)^2)≤e₀) :
    p.mean (fun e => (M e)^2)≤2*b^2+2*e₀ := by
  have h := preDeletion p ({()} : Finset Unit) (fun _ => M) (fun _ _ => b) (fun _ => H)
    (fun _ _ => mz) (fun _ _ => raw) (base := b^2) (err := e₀) (by simp) (by simpa using energy)
  simpa using h

/-- A diffuse error bound on the rational sampler survives arbitrary bounded
root likelihoods. The coefficient draw is fixed at the actual environment. -/
theorem integrated (p : Law E) (coef : E→Law F) (w : E→ℝ) (P : E→Finset α)
    (key : E→α→Cell) (thin : E→α→Finset α) (J : ℕ) (jp : 0<J)
    (r : E→α→F→ℝ) {h c A B ε τ M₁ M₂ grid₂ : ℝ}
    (cz : 0≤c) (az : 0≤A) (bz : 0≤B) (ez : 0≤ε) (tz : 0≤τ)
    (weight : ∀e∈p.support,0≤w e ∧ w e≤h) (hz : 0≤h)
    (cover : ∀e∈p.support,∀i∈P e,key e i∈grid J)
    (contained : ∀e∈p.support,∀i∈P e,∀k∈P e,k∈thin e i → near J (key e i) (key e k))
    (diagonal : ∀e∈p.support,0<w e → ∀i∈P e,(coef e).mean (fun v => r e i v*r e i v)≤A*c)
    (closePair : ∀e∈p.support,0<w e → ∀i∈P e,∀k∈P e,i≠k → k∈thin e i →
      (coef e).mean (fun v => r e i v*r e k v)≤B*(c*c)+τ)
    (farPair : ∀e∈p.support,0<w e → ∀i∈P e,∀k∈P e,i≠k → k∉thin e i →
      (coef e).mean (fun v => r e i v*r e k v)≤ε*(c*c))
    (first : p.mean (fun e => ((P e).card:ℝ))≤M₁)
    (second : p.mean (fun e => ((P e).card:ℝ)^2)≤M₂)
    (cellEnergy : p.mean (fun e => ∑i∈grid J,(GridPointCounts.population (P e) (key e) i)^2)≤grid₂) :
    integral (joint p coef) (fun z => w z.1)
      (fun z => (total (P z.1) (r z.1) z.2)^2) ≤
      h*((A*c)*M₁+((B*c^2+τ)*(13*(J:ℝ)))*grid₂+(ε*c^2)*M₂) := by
  let N := fun e => ((P e).card:ℝ)
  let S := fun e => ∑i∈grid J,(GridPointCounts.population (P e) (key e) i)^2
  let energy := fun e => (coef e).mean (fun v => (total (P e) (r e) v)^2)
  let C := (B*c^2+τ)*(13*(J:ℝ))
  have nc : 0≤C := by dsimp only [C];positivity
  let rhs := fun e => (A*c)*N e+C*S e+(ε*c^2)*(N e)^2
  have line (e) (he : e∈p.support) : w e*energy e≤h*rhs e := by
    have ns : 0≤S e := sum_nonneg (fun _ _ => sq_nonneg _)
    have nn : 0≤N e := Nat.cast_nonneg _
    have nz : 0≤rhs e := by dsimp only [rhs];positivity
    rcases (weight e he).1.eq_or_lt with zero|pos
    · rw [←zero,zero_mul];exact mul_nonneg hz nz
    have b := pairEnergy (coef e) (P e) (thin e) (fun _ => c) (r e) A B ε c τ bz ez tz
      (fun _ _ => ⟨cz,le_rfl⟩) (diagonal e he pos) (closePair e he pos) (farPair e he pos)
    have strip := GridPointCounts.thin (P e) J jp (key e) (cover e he) (thin e) (contained e he)
    push_cast at strip
    have t := mul_le_mul_of_nonneg_left strip (show 0≤B*c^2+τ by positivity)
    simp only [sum_const,nsmul_eq_mul] at b
    have upper : energy e≤rhs e := by
      dsimp only [energy,rhs,C,N,S];nlinarith only [b,t]
    exact (mul_le_mul_of_nonneg_left upper pos.le).trans (mul_le_mul_of_nonneg_right (weight e he).2 nz)
  have all := p.mono line
  have jointEq : integral (joint p coef) (fun z => w z.1) (fun z => (total (P z.1) (r z.1) z.2)^2)=
      p.mean (fun e => w e*energy e) := by
    rw [integral,jointMean]
    exact p.congr (fun e _ => (coef e).mean_scale (w e) (fun v => (total (P e) (r e) v)^2))
  rw [jointEq]
  apply all.trans
  rw [p.mean_scale]
  apply mul_le_mul_of_nonneg_left _ hz
  dsimp only [rhs]
  rw [p.mean_add,p.mean_add,p.mean_scale,p.mean_scale,p.mean_scale]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left first (mul_nonneg az cz))
    (mul_le_mul_of_nonneg_left cellEnergy nc)) (mul_le_mul_of_nonneg_left second (mul_nonneg ez (sq_nonneg _)))

end IntegratedGridResidual
#print axioms IntegratedGridResidual.preDeletion
#print axioms IntegratedGridResidual.integrated
