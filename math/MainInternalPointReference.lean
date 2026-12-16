module

public import MainInternalPhysicalEndpoint

@[expose] public section

/-! Astra 6.2. The exact ordinary reference sum over every physical internal main box. -/
noncomputable section
namespace MainInternalPointReference
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

def density (N e q Q r : ℕ) (θ : ℝ) (v : ℕ×ℕ) : ℝ :=
  let z := ⌊FifthChildFieldCount.radius N q Q r v⌋₊
  SmoothRatios.Ψ (2^next N e θ) z/z

def mass (N e q Q r : ℕ) (θ : ℝ) (s : ZMod q) :=
  ∑v∈childBox q (y N) (M N) (internalWidth N e) Q r s,density N e q Q r θ v

theorem point (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,∀θ : ℝ,
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,
    ∀v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    exp (-(965/1000:ℝ)*H N)≤density N e q Q r θ v := by
  filter_upwards [retained rh 0 le_rfl,eventually_gt_atTop (0:ℕ)] with N prices np
  intro e q θ lo hi θp θhi ne qp qhi Q hQ r hr s v hv
  let V := internalWidth N e
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  have d : FifthChildAlgebra.PointData q (y N) (M N) V Q r s v := by
    with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
  have bp := (Nat.zero_le v.1).trans_lt d.below
  have br : 0<(v.2:ℝ) := Nat.cast_pos.mpr bp
  have bV := denominatorLe d.denominator
  have b2 : V≤2*v.2 := by
    have l := (denominatorData d.denominator).2.1
    exact (mul_comm v.2 2) ▸ (Nat.lt_mul_of_div_lt l (by decide)).le
  have strip : (V:ℝ)/2≤v.2 := (div_le_iff₀ (by norm_num)).mpr (by
    have a : (V:ℝ)≤2*v.2 := by exact_mod_cast b2
    linarith only [a])
  have hp : 0<h := Int.natAbs_pos.mpr (FifthChildAlgebra.stepPositive d).ne'
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) br.le
  have t1 : t≤1 := (div_le_one br).mpr (Nat.cast_le.mpr d.below.le)
  let X := ShortScorePhysicalWidth.outer N q h v.2 t
  have xp : 0<X := (FifthHighEndpoint.outerLog np qp hp bp (t:=t)).1
  have val := prices e q h v.2 θ t X lo hi θp θhi ne qp qhi hp (FifthChildAlgebra.stepBound d) strip bV t0 t1
    (by simp only [rpow_zero,mul_one];linarith only [xp]) le_rfl
  exact val.2.2.2

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,∀θ : ℝ,
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (by letI : Fact q.Prime := ⟨pr⟩
        exact badProbability q (y N) (M N) (internalWidth N e)≤exp (-(24/25:ℝ)*H N)) ∧
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    ¬deficient q (y N) (M N) (internalWidth N e) Q r s →
    exp ((4/1000:ℝ)*H N)≤mass N e q Q r θ s := by
  filter_upwards [point rh,MainInternalRationalLaw.original rh grh,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1000] with N p law big
  intro e q θ lo hi θp θhi ne pr qlo qhi
  have ⟨bad,counts⟩ := law e q lo hi pr qlo qhi
  refine ⟨bad,?_⟩
  intro Q hQ r hr s admiss good
  let S := childBox q (y N) (M N) (internalWidth N e) Q r s
  have all := sum_le_sum (s:=S) (p e q θ lo hi θp θhi ne pr.pos qhi Q hQ r hr s)
  simp only [sum_const,nsmul_eq_mul] at all
  have size := counts Q hQ r hr s admiss good
  have main := (mul_le_mul_of_nonneg_right size (exp_pos (-(965/1000:ℝ)*H N)).le).trans all
  apply le_trans _ main
  rw [show (exp ((97/100:ℝ)*H N))/2*exp (-(965/1000:ℝ)*H N)=(exp ((97/100:ℝ)*H N)*exp (-(965/1000:ℝ)*H N))/2 by ring,←exp_add]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
  apply exp_le_exp.mpr
  linarith only [big,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end MainInternalPointReference
#print axioms MainInternalPointReference.original
