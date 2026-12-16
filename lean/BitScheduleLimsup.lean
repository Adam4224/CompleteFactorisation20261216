module

public import BitScheduleEnvelope

@[expose] public section

/-! Astra 6.2. A limsup bound for exactly one initialized program from
its actual composite-epoch odds and bit costs. All fixed-index
bounds apply only eventually. Finite exceptional inputs use the fallback. -/
noncomputable section
namespace BitScheduleLimsup
open Filter Real IntegerInputScales BitFactoringProgram
open FairStoppedSuffix FairStoppedSuffix.Reader UniformRecursiveProgram
open PrintedDovetailRound RecursiveDovetailPrice
open scoped BigOperators Topology
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000
variable (attempt : Attempts)

def CompositePrice (j : ℕ) (c : ℝ) := ∀ᶠ d : ℕ in atTop, NativeLiteralPrimeTest.test d=false →
  ∃q : ℝ, 0<q ∧ q≤1-(attempt d j).fail ∧
    ((attempt d j).ticks+1)/q≤exp (c*H d)

theorem fixed (s j : ℕ) (jpos : 0<j) (c : ℝ) (cp : 0≤c) (assumption : CompositePrice attempt j c)
    {η : ℝ} (ηpos : 0<η) :
    ∀ᶠ N : ℕ in atTop,(program attempt s N).mean time≤exp ((c+η)*H N) := by
  obtain ⟨u,um⟩:=Filter.eventually_atTop.mp assumption
  obtain ⟨v,geo⟩:=CompleteScheduleGeometry.geometry
  let cutoff:=max u v
  let small:=smallInputs attempt s cutoff
  have sn : 0≤small := Finset.sum_nonneg fun _ _=>UniformRecursiveProgram.nonneg _
  obtain ⟨K,kp,envelope⟩:=BitScheduleEnvelope.polynomial c cp s j small sn
  filter_upwards [eventually_ge_atTop (max cutoff 2),FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    (NativePrimeClockRate.polynomial K kp (s+9)).eventually (gt_mem_nhds ηpos)] with N big hn tiny
  have vc : v≤N := (le_max_right _ _).trans ((le_max_left _ _).trans big)
  have g:=geo N N vc le_rfl
  have factor : 1≤exp (c*H N) := one_le_exp (mul_nonneg cp g.1)
  have price:=BitFactoringProgram.price attempt s N j cutoff
    (lt_of_lt_of_le (by decide : 1<2) ((le_max_right _ _).trans big)) jpos _ factor
  have h := price (fun d _ old le verdict=>by
    obtain ⟨q,qp,pass,paid⟩:=um d ((le_max_left _ _).trans old) verdict
    exact ⟨q,qp,pass,paid.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (geo d N ((le_max_right _ _).trans old) le).2.1 cp))⟩)
  apply (h.trans (envelope N g.1 g.2.2)).trans
  have kpos : 0<K*((N.size:ℝ)+1)^(s+9) := mul_pos kp (pow_pos (by positivity) _)
  have polynomial := (div_lt_iff₀ hn).mp tiny
  have kk : K*((N.size:ℝ)+1)^(s+9)≤exp (η*H N) :=
    (exp_log kpos).symm.le.trans (exp_le_exp.mpr polynomial.le)
  apply (mul_le_mul_of_nonneg_right kk (exp_pos _).le).trans_eq
  rw [←exp_add]
  ring_nf

/-- The asymptotic claim is the epsilon form of a limsup upper bound;
neither an effective convergence rate nor an attaining schedule is used. -/
theorem uniform (s : ℕ) (target : ℝ)
    (family : ∀ε : ℝ,0<ε→∃j : ℕ,0<j ∧ ∃c : ℝ,0≤c ∧ c≤target+ε ∧ CompositePrice attempt j c) :
    ∀η : ℝ,0<η → ∀ᶠ N : ℕ in atTop,(program attempt s N).mean time≤exp ((target+η)*H N) := by
  intro η pos
  obtain ⟨j,jpos,c,cp,close,works⟩:=family (η/2) (half_pos pos)
  filter_upwards [fixed attempt s j jpos c cp works (half_pos pos),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N result h
  exact result.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [close] : c+η/2≤target+η) h))

end BitScheduleLimsup
set_option linter.hashCommand false in
#print axioms BitScheduleLimsup.uniform
