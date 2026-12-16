module

public import RetainedProgressionCharge
public import PhysicalPhaseBudget

@[expose] public section

/-! Astra 6.2. Both scalar tests have bounded range. The absolute error
in one physical phase includes the exact error from its cardinality. -/
noncomputable section
namespace PositivePhaseDeviation
open Finset Real PhysicalSignedPhase PhysicalPhases PhasePooling ContentProjection
open scoped BigOperators Classical

theorem between (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀(x len h k K b a y : ℕ) (o : Test y) (X θ trim debt : ℝ),
    0<h*k → 2*(h*k)≤len → k=K*b → h.Coprime K → supportedOn b h → h.Coprime a →
    ((x+len:ℕ):ℝ)≤X → 1≤θ → log X-trim-log θ≤log (len:ℝ) →
    33*log (((h*k:ℕ):ℝ)*θ)-15*log X+15*log (PhysicalProgressionMargin.parent o:ℝ)+32*trim≤ -32*debt →
    let A := mean (cell x len h) (fun n => n.gcd K) o.read (a.gcd K)
    |average (ProgressionSieve.progression (x+1) len (h*k) a) o.read-A|≤
      4*C*exp (-debt)+4*((h*k:ℕ):ℝ)/len := by
  obtain ⟨C,cz,all⟩ := PhysicalProgressionMargin.normalized grh
  refine ⟨C,cz,?_⟩
  intro x len h k K b a y o X θ trim debt mp wide fact cop supp unit endCap angle ran paid A
  let m := h*k
  let t := a.gcd m
  let P := ProgressionSieve.progression (x+1) len m a
  let S := pool (x+1) len m t
  let φ : ℝ := (m/t).totient
  let E := |(∑n∈P,o.read n)-(∑n∈S,o.read n)/φ|
  let v := average S o.read
  have lp : 0<len := by omega
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have p := (PhysicalPhases.principal (x+1) len m a mp wide o.read (le_refl E))
  change |average P o.read-v|≤(E+2*|v|)/(P.card:ℝ) at p
  have bound := all y x len m a o X θ trim debt mp lp endCap angle ran paid
  change E*((m:ℝ)/len)≤2*C*exp (-debt) at bound
  have den := (SignedPhases.cardinality (x+1) len m a mp wide).1
  change ((len:ℝ)/m)/2≤(P.card:ℝ) at den
  have cp := (half_pos (div_pos lr mr)).trans_le den
  have lim : E≤(2*C*exp (-debt))*((len:ℝ)/m) := by
    calc E=E*((m:ℝ)/len)*((len:ℝ)/m) := by field_simp
         _≤_ := mul_le_mul_of_nonneg_right bound (div_nonneg lr.le mr.le)
  have delta := mul_le_mul_of_nonneg_left (show (len:ℝ)/m≤2*(P.card:ℝ) by linarith only [den])
    (show 0≤2*C*exp (-debt) by positivity)
  have two : 2≤(4*(m:ℝ)/len)*(P.card:ℝ) := by
    have factor := mul_le_mul_of_nonneg_left den (show 0≤4*(m:ℝ)/len by positivity)
    exact (by field_simp [lr.ne',mr.ne'] <;> ring : (2:ℝ)=(4*(m:ℝ)/len)*(((len:ℝ)/m)/2)).le.trans factor
  have range := PhysicalPhaseBudget.cap S o.read zero_le_one (fun n => (o.unit n).2)
  have vz : 0≤v := div_nonneg (sum_nonneg (fun n _ => (o.unit n).1)) (Nat.cast_nonneg _)
  change v≤1 at range
  rw [abs_of_nonneg vz] at p
  have err := p.trans ((div_le_iff₀ cp).mpr (show E+2*v≤(4*C*exp (-debt)+4*(m:ℝ)/len)*(P.card:ℝ) by
     nlinarith only [lim,delta,two,range]))
  have tg : t=a.gcd K := content fact supp unit
  have pooled : S=CellPeriods.fibre x len h K (a.gcd K) := by
    dsimp only [S];rw [tg];exact poolIsFibre _ _ _ _ _ _ _ fact cop supp (Nat.gcd_dvd_right a K)
  have vEq : v=A := by dsimp only [v,average];rw [pooled];rfl
  rw [←vEq];exact err

end PositivePhaseDeviation
#print axioms PositivePhaseDeviation.between
