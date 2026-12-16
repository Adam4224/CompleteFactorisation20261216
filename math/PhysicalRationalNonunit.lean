module

public import PhysicalCrtGuardTransfer
public import MainRoutedEarlyExcess
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. On the main rational proposal law, the full mass of
field primes dividing the factoring input is exponentially small. -/
noncomputable section
namespace PhysicalRationalNonunit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open private slotOverhead from OriginalPhysicalSetupPool
open scoped Classical BigOperators Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 3400000

theorem finite {N M : ℕ} (pos : 0<N) (_fp : 0<(fieldPrimes M).card) (op : 0<(offsets M).card) :
    originalMean M (fun Q _=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1) ≤ (N.size:ℝ)/((fieldPrimes M).card:ℝ) := by
  let bad:=(fieldPrimes M).filter (fun (Q : ℕ)=>¬IsUnit (Q:ZMod N))
  have sub : bad⊆N.primeFactors := by
    intro Q h
    obtain ⟨field,div⟩:=mem_filter.mp h
    have prime:=(fieldPrimeData field).1
    exact Nat.mem_primeFactors.mpr ⟨prime,by
      by_contra hd
      exact div ((ZMod.isUnit_iff_coprime Q N).mpr (prime.coprime_iff_not_dvd.mpr hd)),pos.ne'⟩
  have cap : (bad.card:ℝ)≤N.size:=Nat.cast_le.mpr ((card_le_card sub).trans (TotientLoss.primeCount N pos).le)
  have count : (∑Q∈fieldPrimes M,if IsUnit (Q:ZMod N) then (0:ℝ) else 1)=(bad.card:ℝ) := by
    dsimp only [bad]
    rw [←sum_boole]
    apply sum_congr rfl
    intro Q _
    by_cases h : IsUnit (Q:ZMod N) <;> simp [h]
  have opR : 0<((offsets M).card:ℝ):=Nat.cast_pos.mpr op
  unfold originalMean envSize
  simp only [sum_const,nsmul_eq_mul,←mul_sum,count]
  rw [mul_comm ((fieldPrimes M).card:ℝ),mul_div_mul_left _ _ opR.ne']
  exact div_le_div_of_nonneg_right cap (Nat.cast_nonneg _)

theorem original (rh : RiemannHypothesis) (K : ℝ) (_kp : 0<K) : ∀ᶠ N : ℕ in atTop,
    originalMean (M N) (fun Q _=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1)≤exp (-(K*H N)) := by
  filter_upwards [mainRanges,fieldAndWidthTop.1.eventually_ge_atTop 32,primeMargins,slotOverhead,
    scaleTop.eventually_ge_atTop (2*(K+1)),timeTop.eventually_gt_atTop 0,
    workTop.eventually_ge_atTop (4*log 32),FifthIncomingPooledBudget.parentDenominatorLower rh,
    eventually_gt_atTop (0:ℕ)] with N ranges m32 margins bits scale hp wide lots Np
  let X:ℝ:=M N
  have xp : 0<X:=Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have lx : 0<log X:=log_pos (by dsimp only [X];exact_mod_cast (show 1<M N by omega))
  have half : 32≤X^(1/4:ℝ):=by
    rw [rpow_def_of_pos xp]
    apply (exp_log (by norm_num : (0:ℝ)<32)).symm.le.trans (exp_le_exp.mpr _)
    linarith only [wide,ranges.2.2.2.2.1]
  have hlog:=log_le_rpow_div xp.le (show (0:ℝ)<1/4 by norm_num)
  have line : 8*log X≤X^(1/2:ℝ) := by
    rw [show (1/2:ℝ)=1/4+1/4 by norm_num,rpow_add xp]
    nlinarith only [hlog,mul_le_mul_of_nonneg_right half (rpow_nonneg xp.le (1/4:ℝ))]
  have field:=fieldCount rh m32 margins.2.1
  have big : exp ((K+1)*H N)≤((fieldPrimes (M N)).card:ℝ) := calc
    _ ≤ X^(1/2:ℝ) := by
      rw [rpow_def_of_pos xp]
      apply exp_le_exp.mpr
      have d:=mul_le_mul_of_nonneg_right scale hp.le
      change 2*(K+1)*H N≤workScale N at d
      linarith only [d,ranges.2.2.2.2.1]
    _ ≤ X/(8*log X) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) lx)).mpr
      have a:=mul_le_mul_of_nonneg_left line (rpow_nonneg xp.le (1/2:ℝ))
      rw [←rpow_add xp,show (1/2:ℝ)+1/2=1 by norm_num,rpow_one] at a
      exact a
    _ ≤ _ := field
  have fp:= (exp_pos _).trans_le big
  have off : 0<(offsets (M N)).card:=by
    by_contra h
    have z:=Nat.eq_zero_of_not_pos h
    have live:=lots.2.2.1
    simp only [envSize,z,Nat.cast_zero,mul_zero,lt_self_iff_false] at live
  have bound:=finite Np (Nat.cast_pos.mp fp) off
  have numerator : (N.size:ℝ)≤exp (H N):=by linarith only [bits]
  apply bound.trans
  calc _ ≤ exp (H N)/exp ((K+1)*H N) := (div_le_div_of_nonneg_right numerator fp.le).trans (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) big)
       _ = _ := by rw [←exp_sub];congr 1;ring

end PhysicalRationalNonunit
#print axioms PhysicalRationalNonunit.original
