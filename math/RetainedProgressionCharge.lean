module

public import PhysicalProgressionMargin
public import FixedContentBand

@[expose] public section

/-! Astra 6.2. A conditioned-content estimate transports to one of the
actual scalar progressions on its original modulus. The remainder uses
the finite endpoints and the full dyadic parent surcharge. -/
noncomputable section
namespace RetainedProgressionCharge
open Finset Real PhysicalSignedPhase PhysicalPhases PhasePooling ContentProjection
open scoped BigOperators Classical

theorem phase (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀(x len h k K b a y : ℕ) (o : Test y) (X θ trim debt : ℝ),
    0<h*k → 2*(h*k)≤len → k=K*b → h.Coprime K → supportedOn b h → h.Coprime a →
    ((x+len:ℕ):ℝ)≤X → 1≤θ → log X-trim-log θ≤log (len:ℝ) →
    33*log (((h*k:ℕ):ℝ)*θ)-15*log X+15*log (PhysicalProgressionMargin.parent o:ℝ)+32*trim≤ -32*debt →
    average (ProgressionSieve.progression (x+1) len (h*k) a) o.read ≤
    3*mean (cell x len h) (fun n => n.gcd K) o.read (a.gcd K)+4*C*exp (-debt) := by
  obtain ⟨C,cz,all⟩ := PhysicalProgressionMargin.normalized grh
  refine ⟨C,cz,?_⟩
  intro x len h k K b a y o X θ trim debt mp wide split cop supp unit endCap angle ran paid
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
  have mass := all y x len m a o X θ trim debt mp lp endCap angle ran paid
  change E*((m:ℝ)/len)≤2*C*exp (-debt) at mass
  have pr := PhysicalPhases.principal (x+1) len m a mp wide o.read (le_refl E)
  change |average P o.read-v| ≤ (E+2*|v|)/(P.card:ℝ) at pr
  have vz : 0≤v := div_nonneg (sum_nonneg (fun n _ => (o.unit n).1)) (Nat.cast_nonneg _)
  rw [abs_of_nonneg vz] at pr
  have card := (SignedPhases.cardinality (x+1) len m a mp wide).1
  change ((len:ℝ)/m)/2≤(P.card:ℝ) at card
  have cp := (half_pos (div_pos lr mr)).trans_le card
  have c1 : (1:ℝ)≤P.card := Nat.one_le_cast.mpr (Nat.cast_pos.mp cp)
  have miss : E≤(2*C*exp (-debt))*((len:ℝ)/m) := by
    calc E=E*((m:ℝ)/len)*((len:ℝ)/m) := by field_simp
         _≤_ := mul_le_mul_of_nonneg_right mass (div_nonneg lr.le mr.le)
  have hz : 0≤2*C*exp (-debt) := by positivity
  have en : E≤(4*C*exp (-debt))*(P.card:ℝ) := by
    have e := mul_le_mul_of_nonneg_left (show (len:ℝ)/m≤2*(P.card:ℝ) by linarith only [card]) hz
    nlinarith only [miss,e]
  have vl := mul_le_mul_of_nonneg_left c1 vz
  have above := (abs_le.mp pr).2.trans (show (E+2*v)/(P.card:ℝ)≤4*C*exp (-debt)+2*v from
    (div_le_iff₀ cp).mpr (by nlinarith only [en,vl]))
  have tg : t=a.gcd K := content split supp unit
  have pooled : S=CellPeriods.fibre x len h K (a.gcd K) := by
    dsimp only [S];rw [tg]
    exact poolIsFibre x len h k K b _ split cop supp (Nat.gcd_dvd_right a K)
  have vEq : v=mean (cell x len h) (fun n => n.gcd K) o.read (a.gcd K) := by
    dsimp only [v,average];rw [pooled];rfl
  rw [←vEq]
  change average P o.read≤_
  linarith only [above]

end RetainedProgressionCharge
#print axioms RetainedProgressionCharge.phase
