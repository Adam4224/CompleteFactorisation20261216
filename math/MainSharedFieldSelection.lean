module

public import MainSelectedBand
public import MainOriginalCountExcess

@[expose] public section

/-! Astra 6.2. Native linear debit for an arbitrary child event on the
same original field at every internal main level of the fixed schedule. -/
noncomputable section
namespace MainSharedFieldSelection
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic MainSelectedBand
open scoped Classical BigOperators Topology
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u := originalSampler N large sp
    let f := fieldForm A
    let V := internalWidth N e
    let T := childReference q (y N) (M N) V*envelope N q V o.ask
    ∀(bad : MarkFunction q Prop) (keep : PointMask q),
    let mass := markedMean u (M N) f (fun Q r s xs => if bad Q r s xs then 1 else 0)
    markedMean u (M N) f (fun Q r s xs => if bad Q r s xs then
      selected N θ A o.ask keep Q r s xs else 0) ≤
      ((D N)^(17001:ℝ)*mass+8*(D N)^(-(7/2:ℝ)*B N))*T := by
  filter_upwards [MainOriginalCountExcess.original rh grh ω ω0,
    MainWeightedGlobalMean.original rh grh ω ω0,
    OriginalMainCountAtPrintedStep.original rh grh ω ω0,
    IntegerInputScales.geometry] with N tail mean signed geo
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp u f V T bad keep mass
  letI : Fact q.Prime := ⟨pr⟩
  let Z := fun Q r (s : ZMod q) xs => MainOriginalFibreMoment.hits N θ A o.ask Q r s
    (PhysicalFiniteSampler.decode (n+2) xs)
  let k := (D N)^(17001:ℝ)*T
  let h := (D N)^(-(7/2:ℝ)*B N)
  let t := h*T
  have dp : 0<D N := zero_lt_one.trans_le geo.1
  have tp : 0<T := (exp_pos _).trans_le (signed n e q deg elo ehi pr qlo qhi rough o A large sp).2.1
  have hp : 0<h := rpow_pos_of_pos dp _
  have tpos : 0<t := mul_pos hp tp
  have square : t^2=(D N)^(-7*B N)*T^2 := by
    rw [show t=h*T by rfl,mul_pow]
    congr 1
    change ((D N)^(-(7/2:ℝ)*B N))^2=_
    rw [←Real.rpow_mul_natCast dp.le]
    congr 1
    ring
  have cap := (tail n e q deg elo ehi pr qlo qhi rough o A large sp).1
  have cap' : markedMean u (M N) f (fun Q r s xs => (max (Z Q r s xs-k) 0)^2)≤5*t^2 := by
    rw [square]
    exact cap.trans_eq (by ring)
  have mt := (mean n e q deg elo ehi pr qlo qhi rough o A large sp).2.1
  have cut := MainSelectedBand.debit (M:=M N) u f Z (selected N θ A o.ask keep) bad k t tpos
    (subcount N θ A o.ask keep)
  calc
    _ ≤ _ := cut
    _ ≤ k*mass+(t*3+(1/t)*(5*t^2)) := add_le_add_right (add_le_add
      (mul_le_mul_of_nonneg_left mt tpos.le)
      (mul_le_mul_of_nonneg_left cap' (div_nonneg zero_le_one tpos.le))) _
    _ = _ := by
      rw [show (1/t)*(5*t^2)=5*t by field_simp [tpos.ne'] <;> ring]
      dsimp only [k,t,h]; ring

/-- Summation over arbitrarily many complete bands on one fixed field.
Both the event and the per-point masks can inspect its full tape. -/
theorem pooled {ι : Type*} [DecidableEq ι] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀(bands : Finset ι) (o : ι→Mode e (next N e θ) ω ω0) (a : ι→ℝ), (∀j∈bands,0≤a j) →
    ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u := originalSampler N large sp
    let f := fieldForm A
    let V := internalWidth N e
    let T := fun j => childReference q (y N) (M N) V * envelope N q V (o j).ask
    ∀(bad : MarkFunction q Prop) (keep : ι→PointMask q),
    let mass := markedMean u (M N) f (fun Q r s xs => if bad Q r s xs then 1 else 0)
    markedMean u (M N) f (fun Q r s xs => ∑j∈bands,
      a j*(if bad Q r s xs then selected N θ A (o j).ask (keep j) Q r s xs else 0)) ≤
      ((D N)^(17001:ℝ)*mass+8*(D N)^(-(7/2:ℝ)*B N))*(∑j∈bands,a j*T j) := by
  filter_upwards [original rh grh ω ω0] with N one
  intro n e q deg elo ehi pr qlo qhi rough θ bands o a az A large sp u f V T bad keep mass
  letI : Fact q.Prime := ⟨pr⟩
  let k := (D N)^(17001:ℝ)*mass+8*(D N)^(-(7/2:ℝ)*B N)
  rw [sumOnMarks,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [scaleOnMarks]
  exact (mul_le_mul_of_nonneg_left (one n e q deg elo ehi pr qlo qhi rough (o j) A large sp bad (keep j))
      (az j hj)).trans_eq (by change a j*(k*T j)=k*(a j*T j); ring)

end MainSharedFieldSelection
#print axioms MainSharedFieldSelection.original
#print axioms MainSharedFieldSelection.pooled
