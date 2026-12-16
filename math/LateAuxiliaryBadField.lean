module

public import LateAuxiliaryMarkNormalization
public import PrivateSplitSupply

@[expose] public section

/-! Astra 6.2. The original field-prime divisor branch is exponentially
rare at the true late auxiliary height, even under prospective marking. -/
noncomputable section
namespace LateAuxiliaryBadField
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open FifthOwnRationalPopulation (rootScale scaleTop envLower workScale workTop)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 6300000
set_option maxRecDepth 15000

def test (N Q : ℕ) : ℝ := if Q∣N then 1 else 0

theorem count {M N : ℕ} (m32 : 32≤M) (N0 : 0<N) :
    (((fieldPrimes M).filter (·∣N)).card:ℝ)≤log (N:ℝ) := by
  let F := fieldPrimes M
  let A := F.filter (·∣N)
  have a : (A.card:ℝ)≤PrivateSplitSupply.logMass A := by
    calc
      _ = ∑ _x∈A,(1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro Q hQ
        have g := (fieldPrimeData (mem_filter.mp hQ).1).2.1
        have ql : (4:ℝ)≤Q := by exact_mod_cast (show 4≤Q by omega)
        have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
        have l4 : (1:ℝ)≤log 4 := by
          rw [show (4:ℝ)=2^2 by norm_num,log_pow]
          norm_num only [Nat.cast_ofNat]
          linarith only [l2]
        exact l4.trans (log_le_log (by norm_num) ql)
  have h := PrivateSplitSupply.ramified N0 F (fun Q hQ=>(mem_filter.mp hQ).2)
  exact a.trans h

theorem prospective (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,[NeZero q] →
      avg q (fieldHeight j N) (fun Q _=>test N Q)≤exp (-workScale N/4) := by
  have dp := (scalePos late (first j)).2.1
  have dU : du j≤3/2 := by unfold du;linarith only [(baseRange late).2]
  have dh : (1/2:ℝ)<1/du j := (lt_div_iff₀ dp).mpr (by linarith only [dU])
  let ht := AuxiliaryFieldGeometry.heightTop (du j) dp
  filter_upwards [ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,scales late (firstInTable j),
    (heightScale (du j) dp).eventually (lt_mem_nhds dh),workTop.eventually_gt_atTop 0,
    workTop.eventually_ge_atTop (8*log 64),scaleTop.eventually_ge_atTop 1,lamTop.eventually_ge_atTop 1,
    AuxiliaryPrintedEndpoint.timeFraction.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32)),
    eventually_gt_atTop (0:ℕ)] with N M32 MpPrice sc Ml W0 Wg A0 L0 Hl N0
  intro q _inst
  let M := fieldHeight j N
  let F := fieldPrimes M
  let A := F.filter (·∣N)
  let R := offsets M
  have M1 : 1<M := (by decide : 1<32).trans_le M32
  have ML : 0<log (M:ℝ) := log_pos (Nat.one_lt_cast.mpr M1)
  have MR : 0<(M:ℝ) := (by norm_num : (0:ℝ)<1).trans_le (Nat.one_le_cast.mpr M1.le)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have envLow := envLower rh M32 MpPrice
  have env : 0<envSize M := (div_pos (sq_pos_of_pos MR) (mul_pos (by norm_num) ML)).trans_le envLow
  have RL : (R.card:ℝ)≤M := by
    apply Nat.cast_le.mpr
    have incr : R⊆Icc 1 M := by
      intro x hx
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
      exact mem_Icc.mpr ⟨(by omega),hi.trans (by omega)⟩
    simpa using card_le_card incr
  have Mle : M≤N := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<(2:ℕ)))).trans sc.2.2.2.2.2
  have Nly : log (M:ℝ)≤log (N:ℝ) := log_le_log MR (Nat.cast_le.mpr Mle)
  have E : log (N:ℝ)>0 := ML.trans_le Nly
  have fst : avg q M (fun Q _=>test N Q)≤(A.card:ℝ)*(R.card:ℝ)*(q:ℝ)/(envSize M*q) := by
    unfold avg
    apply div_le_div_of_nonneg_right _ (mul_pos env qp).le
    have h := sum_le_sum (s:=F) (fun Q _ => show (∑_t∈labels q M Q,test N Q)≤
        (R.card:ℝ)*q*test N Q by
      have sub : labels q M Q⊆R ×ˢ (univ : Finset (ZMod q)) := filter_subset _ _
      have nn : 0≤test N Q := by unfold test;split <;> norm_num
      have z := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>nn)
      simpa only [sum_const,card_product,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul] using z)
    refine h.trans_eq ?_
    rw [←mul_sum]
    simp only [test,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    ring
  have cN := count M32 N0
  have bound : (A.card:ℝ)*(R.card:ℝ)*(q:ℝ)/(envSize M*q)≤
      64*log (N:ℝ)*log (M:ℝ)/(M:ℝ) := by
    have z := mul_le_mul cN RL (Nat.cast_nonneg _) E.le
    have k := mul_le_mul_of_nonneg_right z qp.le
    have dd := mul_le_mul_of_nonneg_right envLow qp.le
    refine (div_le_div₀ (by positivity) k (mul_pos (div_pos (sq_pos_of_pos MR) (mul_pos (by norm_num) ML)) qp) dd).trans_eq ?_
    field_simp [qp.ne',MR.ne',ML.ne']
  have logMh : workScale N/2≤log (M:ℝ) := by
    have z := ((lt_div_iff₀ W0).mp Ml).le
    change 1/2*workScale N≤log (M:ℝ) at z
    linarith only [z]
  have lH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans L0) A0
  have lW : lam N≤workScale N/32 := by
    have z := ((div_lt_iff₀ W0).mp Hl).le
    linarith only [lH,z]
  have lM : log (log (M:ℝ))≤lam N := log_le_log ML Nly
  have log64 : log 64≤workScale N/8 := by linarith only [Wg]
  have small : 64*log (N:ℝ)*log (M:ℝ)≤exp (log (M:ℝ)/2) := by
    apply (log_le_log_iff (mul_pos (mul_pos (by norm_num) E) ML) (exp_pos _)).mp
    rw [log_mul (mul_pos (by norm_num) E).ne' ML.ne',log_mul (by norm_num) E.ne',log_exp]
    change log 64+lam N+log (log (M:ℝ))≤log (M:ℝ)/2
    linarith only [lW,lM,log64,logMh,W0]
  apply fst.trans (bound.trans _)
  have r := div_le_div_of_nonneg_right small MR.le
  refine r.trans ?_
  have eq : exp (log (M:ℝ)/2)/(M:ℝ)=exp (-(log (M:ℝ))/2) := by
    simpa only [exp_log MR] using (show exp (log (M:ℝ)/2)/exp (log (M:ℝ))=
      exp (-(log (M:ℝ))/2) by rw [←exp_sub];congr 1;ring)
  rw [eq,exp_le_exp]
  linarith only [logMh]

end LateAuxiliaryBadField
#print axioms LateAuxiliaryBadField.prospective
