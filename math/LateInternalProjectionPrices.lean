module

public import LateInternalRational
public import MainInternalRationalLaw
public import PrintedMainPrefixPrice

@[expose] public section

/-! Astra 6.2. Height and product restrictions for the actual moving internal boxes. -/
noncomputable section
namespace LateInternalProjectionPrices
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthOwnRationalPopulation (scaleTop timeTop workTop workScale mainRanges rootScale)
open MainInternalRational (baseTop)
open FifthChildRationalPopulation NativeLateMainSchedule LateInternalGeometry
open PrintedMainWeightedEnergy (prefixError)
open scoped Classical Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

theorem sizes {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,lower k N≤e → e≤upper k N → 0<q → q≤2^e →
      let V:=width k N e
      32≤V ∧ V≤width k N (topBits N) ∧ log (q:ℝ)≤workScale N/3 ∧
      y N≤3*M N/4 ∧ V≤3*M N/4 ∧ q≤3*M N/4 ∧ productEnd (M N) V≤(M N)^2 := by
  filter_upwards [reserveReady late,NativeLateMainDenominator.width0 late,mainRanges,
    MainInternalRationalLaw.guards,workTop.eventually_ge_atTop 10,baseTop.eventually_ge_atTop 32,
    FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 32] with N ready lar main printed Wbig bot many
  intro e q lo hi qp qhi V
  have vl := (Nat.pow_le_pow_right (by decide : 0<2) (NativeLateMainIncoming.baseMonotone late N)).trans
    (Nat.pow_le_pow_right (by decide) (LateInternalRational.baseFits lo))
  have vu:=widthMonotone k N (hi.trans ready.2.2.2.2.1)
  have v32 : 32≤V:=bot.trans vl
  have vp : 0<(V:ℝ):=Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have mp : 0<(M N:ℝ):=Nat.cast_pos.mpr ((by decide : 0<32).trans_le many)
  have qR : 0<(q:ℝ):=Nat.cast_pos.mpr qp
  have qlog : log (q:ℝ)≤workScale N/3:=by
    have l:=log_le_log qR (Nat.cast_le.mpr qhi)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at l
    exact (l.trans (Emono hi)).trans ready.2.2.2.2.2.2
  have vLog:log (V:ℝ)≤(350/1000:ℝ)*workScale N:=(log_le_log vp (Nat.cast_le.mpr vu)).trans lar
  have mlog : workScale N≤log (M N:ℝ):=main.2.2.2.2.1
  have qq:2*q≤M N:=by
    have e: 2*(q:ℝ)≤(M N:ℝ):=(log_le_log_iff (mul_pos (by norm_num) qR) mp).mp (by
      rw [log_mul (by norm_num) qR.ne'];linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),qlog,mlog,Wbig])
    exact_mod_cast e
  have vv:V^2≤M N:=by
    have v:(V:ℝ)^2≤(M N:ℝ):=(log_le_log_iff (sq_pos_of_pos vp) mp).mp (by
      rw [log_pow,Nat.cast_ofNat];linarith only [vLog,mlog,Wbig])
    exact_mod_cast v
  have v2:2*V≤M N:=le_trans (by nlinarith only [Nat.mul_le_mul_right V ((by decide : 2≤32).trans v32)] : 2*V≤V^2) vv
  refine ⟨v32,vu,qlog,(printed 0 1 (Nat.zero_le _) (by norm_num)).1,by omega,by omega,?_⟩
  calc
    productEnd (M N) V≤(M N*V)*V:=Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = M N*(V^2):=by ring
    _ ≤ (M N)^2:=by simpa only [pow_two] using Nat.mul_le_mul_left (M N) vv
end LateInternalProjectionPrices
#print axioms LateInternalProjectionPrices.sizes
