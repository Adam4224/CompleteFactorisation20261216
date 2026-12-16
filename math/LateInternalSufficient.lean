module

public import LateInternalSiteProjection
public import FifthChildAnyModulus

@[expose] public section

/-! Astra 6.2. A supplied rational fibre contains a fixed fraction of the
physical reference mass at every eligible internal level and in both modes. -/
noncomputable section
namespace LateInternalSufficient
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming
open LateInternalGeometry LateInternalProfile
open LateInternalReferenceBudget (scale anchor ceiling normalized K Kp K1)
open LateInternalBandReference (weight)
open LateInternalSiteProjection (sumAt)
open OriginalMainCalibration (Mode)
open FifthOwnRationalPopulation (workScale)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem scaleUpper {q M V y : ℕ} (qp : q.Prime) (a : ℝ) (a0 : 0≤a)
    (w : ℕ→ℝ) (bound : ∀b∈childDenominatorsAt q V,w b≤a) :
    NativeWeightedPooledCentre.scale q M (childNumerators q y M V) (childDenominatorsAt q V) w
      ≤2*a*childReference q y M V := by
  let A := childNumerators q y M V
  let B := childDenominatorsAt q V
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have t0 : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have tb : (q:ℝ)≤2*(q.totient:ℝ) := by
    have h : q≤2*q.totient := by rw [Nat.totient_prime qp];have h := qp.two_le;omega
    exact_mod_cast h
  refine le_trans (b:=((B.card:ℝ)*a)*((A.card:ℝ)/q.totient)/(M:ℝ)) ?_ ?_
  · change (∑ b∈B,w b)*((A.card:ℝ)/q.totient)/M ≤
      ((B.card:ℝ)*a)*((A.card:ℝ)/q.totient)/M
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) t0.le)
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=B) bound
  · have z : (A.card:ℝ)/q.totient≤2*((A.card:ℝ)/q) := calc
      _ ≤ (A.card:ℝ)/((q:ℝ)/2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos q0) ((div_le_iff₀ (by norm_num)).mpr (by linarith only [tb]))
      _ = _ := by ring
    have x := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (mul_nonneg (Nat.cast_nonneg B.card) a0)) (Nat.cast_nonneg M)
    exact x.trans_eq (by unfold childReference;dsimp only [A,B];ring)

theorem selected (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming k N,q.val≤2^e₀ N →
      ∀(o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0) (Q r : ℕ),
      Q∈fieldPrimes (M N) → r∈offsets (M N) → ∀s : ZMod q.val,
      let e := e₀ N
      let V := width k N e
      let c := scale k N e q.val o.ask
      let m := childReference q.val (y N) (M N) V
      let S := childBox q.val (y N) (M N) V Q r s
      0<c ∧ (m/2≤(S.card:ℝ) → c/(8*K^2)≤sumAt k N e Q r s o.ask) := by
  filter_upwards [LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,
    LateInternalSiteProjection.compare late rh grh ω (1/2) ω0 (by norm_num),fit] with N budget compare eligibleAt
  intro q qc o Q r hQ hr s e V c m S
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let b := anchor k N e q.val o.ask
  let w := weight k N e q.val o.ask
  let P := childDenominatorsAt q.val V
  let W := LateInternalPhysicalProjection.total k N e q.val Q r s w
  obtain ⟨bp,cp,_,_,ab,_⟩ := budget q.val o (incomingData q).1 (incomingData q).2.1.le qc
  have Bp : 0<K*b := mul_pos Kp bp
  have entry (v : ℕ) (hv : v∈P) : b/K≤w v ∧ w v≤K*b := by
    obtain ⟨lo,hi⟩ := ab v hv
    change 1/K^2≤w v/(K*b) at lo
    change w v/(K*b)≤1 at hi
    refine ⟨?_,(div_le_one Bp).mp hi⟩
    exact (show b/K=(1/K^2)*(K*b) by field_simp [Kp.ne'] <;> ring).le.trans ((le_div_iff₀ Bp).mp lo)
  have cU : c≤(2*K*b)*m := by
    change NativeWeightedPooledCentre.scale q.val (M N) (childNumerators q.val (y N) (M N) V) P w≤_
    exact (scaleUpper (incomingData q).1 (K*b) Bp.le w (fun v hv=>(entry v hv).2)).trans_eq (by ring)
  have ws : (S.card:ℝ)*(b/K)≤W := by
    change (S.card:ℝ)*(b/K)≤∑v∈S,w v.2
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum (fun v hv=>(entry v.2 ?_).1)
    have data := pointData s hQ hr hv
    exact mem_filter.mpr ⟨data.denominator,FifthChildAnyModulus.denominatorUnit data⟩
  have cmp := compare e eligibleAt q qc o Q r hQ hr s
  change |sumAt k N e Q r s o.ask-W|≤(1/2)*W at cmp
  refine ⟨cp,?_⟩
  intro enough
  have sl : W/2≤sumAt k N e Q r s o.ask := by linarith only [(abs_le.mp cmp).1]
  have mw := (mul_le_mul_of_nonneg_right enough (div_nonneg bp.le Kp.le)).trans ws
  have Kb : 0≤(8:ℝ)*K^2 := mul_nonneg (by norm_num) (sq_nonneg K)
  have z : c/(8*K^2)≤(2*K*b)*m/(8*K^2) := div_le_div_of_nonneg_right cU Kb
  have eq : (2*K*b)*m/(8*K^2)=(m/2*(b/K))/2 := by field_simp [Kp.ne'] <;> ring
  rw [eq] at z
  exact z.trans ((div_le_div_of_nonneg_right mw (by norm_num)).trans sl)
end LateInternalSufficient
set_option linter.hashCommand false in
#print axioms LateInternalSufficient.selected
