module

public import LateAuxiliaryNumeratorScale
public import AuxiliaryActualRationalLaw

@[expose] public section

/-! Astra 6.2. The prescribed tag's retained numerator mass at the
actual displayed twenty auxiliary rows. -/
noncomputable section
namespace PrintedAuxiliaryNumeratorScale
open Filter Real Finset IntegerInputScales AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryTaggedPopulation AuxiliaryFieldGeometry FifthIncoming
open LateAuxiliaryNumeratorScale (allowance)
open FifthOwnRationalPopulation (workScale workTop tops)
open scoped Topology
set_option maxHeartbeats 6500000
set_option maxRecDepth 16500

theorem numerator (rh : RiemannHypothesis) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → p≤alphabet mainD 2048 N →
      (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
      (height d N:ℝ)^(15/16:ℝ)≤
        (tagNumerators q (alphabet mainD a N) (height d N) (alphabet d (value r.width) N) p).card := by
  obtain ⟨d0,a0,md,baseRoom⟩ := constants
  have w0 := (realRow row).1
  let d := AuxiliaryPrintedProfile.d
  let E := value r.width
  let A := a
  let η := (A-1/d/(3*A))/2
  let S := 1/d/(3*A)+η
  let M := height d
  let V := alphabet d E
  have hp : 0<η := half_pos (sub_pos.mpr baseRoom)
  have room : S<A := by
    change 0<(A-1/d/(3*A))/2 at hp
    dsimp only [S,η]
    linarith only [hp]
  have hd := one_div_pos.mpr d0
  have hh := heightScale d d0
  have lo := (AuxiliaryRationalNumerators.scales d E 2049 d0 w0).1
  have eventualLo := (hh.const_mul (31/32:ℝ)).eventually_lt lo
    (by nlinarith only [hd] : (31/32:ℝ)*(1/d)<1/d)
  have small0 : Tendsto (fun N : ℕ => log 16/workScale N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using workTop.inv_tendsto_atTop.const_mul (log 16)
  have small := small0.add (AuxiliaryPrintedEndpoint.timeFraction.const_mul S)
  simp only [mul_zero,add_zero] at small
  have sm := small.eventually_lt (hh.const_mul (1/32:ℝ))
    (mul_pos (by norm_num : (0:ℝ)<1/32) hd)
  filter_upwards [AuxiliaryTaggedPopulation.numerator rh d E mainD A mainD 2048 η
      d0 w0 md a0 md (by norm_num) hp room,
    AuxiliaryRationalNumerators.endpoint d E 2049 d0 w0,
    AuxiliaryPointDensity.cap mainD 2048 md (by norm_num),
    eventualLo,sm,(heightTop d d0).eventually_gt_atTop 0,workTop.eventually_gt_atTop 0]
    with N pop logt cap lt lt' Mpos Wpos
  intro q p pp pc cond
  let T := tops (M N) (V N) p
  have Top := cap p pp pc
  norm_num only [show (2048:ℝ)+1=2049 by norm_num] at Top
  obtain ⟨Tpos,Tr,_⟩ := logt p pp Top
  obtain ⟨_,Sbound⟩ := pop q p pp pc cond
  have MP : 0<(M N:ℝ) := Nat.cast_pos.mpr Mpos
  have TP : 0<(T:ℝ) := Nat.cast_pos.mpr Tpos
  have tz : (M N:ℝ)^(31/32:ℝ)≤T := by
    apply (log_le_log_iff (rpow_pos_of_pos MP _) TP).mp
    rw [log_rpow MP]
    have k : (31/32:ℝ)*log (M N:ℝ) ≤ AuxiliaryRationalNumerators.lower d E 2049 N := by
      apply (div_le_div_iff_of_pos_right Wpos).mp
      rw [mul_div_assoc]
      exact lt.le
    exact k.trans Tr
  have rhol : 16*exp (S*H N)≤(M N:ℝ)^(1/32:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) (rpow_pos_of_pos MP _)).mp
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,log_rpow MP]
    apply (div_le_div_iff_of_pos_right Wpos).mp
    rw [add_div, mul_div_assoc, mul_div_assoc]
    exact lt'.le
  have h :
      (M N:ℝ)^(15/16:ℝ)≤(T:ℝ)/(16*exp (S*H N)) := by
    calc
      _ = (M N:ℝ)^(31/32:ℝ)/(M N:ℝ)^(1/32:ℝ) := by
        rw [←rpow_sub MP]
        norm_num
      _ ≤ _ := div_le_div₀ (Nat.cast_nonneg T) tz (mul_pos (by norm_num) (exp_pos _)) rhol
  change (T:ℝ)*exp (-(S*H N))/16≤
    (tagNumerators q (alphabet mainD a N) (M N) (V N) p).card at Sbound
  have same : (T:ℝ)/(16*exp (S*H N))=(T:ℝ)*exp (-(S*H N))/16 := by
    rw [exp_neg]
    ring
  exact h.trans (same.le.trans Sbound)

theorem relative (rh : RiemannHypothesis) {r : Row} (row : r∈table)
    (C : ℝ) (_C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<p → requests r N q p →
      (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) →
      allowance C q (tops (height d N) (alphabet d (value r.width) N) p)*(q.totient:ℝ)≤
        exp (-workScale N/32)*(tagNumerators q (alphabet mainD a N) (height d N) (alphabet d (value r.width) N) p).card := by
  obtain ⟨d0,_a0,md,_baseRoom⟩ := constants
  have w0 := (realRow row).1
  have ht := heightTop d d0
  have dU : d≤3/2 := by norm_num [d,delta,units,OneNorm.Auxiliary.degreeScale,OneNorm.Auxiliary.scale]
  have dl : (1/2:ℝ)<1/d := (lt_div_iff₀ d0).mpr (by linarith only [dU])
  have size := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [requestCaps row,numerator rh row,
    alphabetPower d mainD 2048 (1/8) d0 md (by norm_num) (by norm_num),
    alphabetPower d d (value r.width) (1/8) d0 d0 w0 (by norm_num),
    ht.eventually_ge_atTop 1,workTop.eventually_gt_atTop 0,
    (heightScale d d0).eventually (lt_mem_nhds dl),size.eventually_ge_atTop (2*C)]
    with N caps num smallQ smallV M1 Wpos Mh smallC
  intro q p pp req cond
  let M := height d N
  let V := alphabet d (value r.width) N
  let T := tops M V p
  have q0 : 0<q := cond.elim (fun e=>e ▸ (by decide)) (fun z=>z.1.pos)
  obtain ⟨_,cq,cp⟩ := caps q p q0 pp req
  have M1r : (1:ℝ)≤M := Nat.one_le_cast.mpr M1
  have LM : 1/2*workScale N≤log (M:ℝ) := ((lt_div_iff₀ Wpos).mp Mh).le
  change 2*C≤(M:ℝ)^(1/8:ℝ) at smallC
  have M0 : 0<(M:ℝ) := zero_lt_one.trans_le M1r
  have qFit : (q:ℝ)≤(M:ℝ)^(1/8:ℝ) := (Nat.cast_le.mpr cq).trans smallQ
  have vFit : (V:ℝ)≤(M:ℝ)^(1/8:ℝ) := smallV
  have er : (M:ℝ)*(M:ℝ)^(1/8:ℝ)=(M:ℝ)^(9/8:ℝ) := by
    rw [show (9/8:ℝ)=1+1/8 by norm_num,rpow_add M0,rpow_one]
  have Tfit : (T:ℝ)≤(M:ℝ)^(9/8:ℝ) := calc
    _ ≤ (M:ℝ)*V := by exact_mod_cast Nat.div_le_self (M*V) (8*p)
    _ ≤ (M:ℝ)*(M:ℝ)^(1/8:ℝ) := mul_le_mul_of_nonneg_left vFit M0.le
    _ = _ := er
  have phi : (q.totient:ℝ)≤(M:ℝ)^(1/8:ℝ) := (Nat.cast_le.mpr (Nat.totient_le q)).trans qFit
  have Wq := rpow_le_rpow (Nat.cast_nonneg q) qFit (by norm_num : (0:ℝ)≤1/32)
  have Wt := rpow_le_rpow (Nat.cast_nonneg T) Tfit (by norm_num : (0:ℝ)≤17/32)
  have left : allowance C q T*(q.totient:ℝ)≤(M:ℝ)^(7/8:ℝ) := by
    unfold allowance SmoothPrefixTransfer.loss
    norm_num only [show (1/2:ℝ)+1/32=17/32 by norm_num]
    rw [←mul_assoc (2:ℝ) C ((q:ℝ)^(1/32:ℝ))]
    have m8 : 0≤(M:ℝ)^(1/8:ℝ) := rpow_nonneg M0.le _
    have m9 : 0≤(M:ℝ)^(9/8:ℝ) := rpow_nonneg M0.le _
    have r1 : 0≤(M:ℝ)^(1/8:ℝ)*((M:ℝ)^(1/8:ℝ))^(1/32:ℝ) :=
      mul_nonneg m8 (rpow_nonneg m8 _)
    have r2 : 0≤(M:ℝ)^(1/8:ℝ)*((M:ℝ)^(1/8:ℝ))^(1/32:ℝ)*((M:ℝ)^(9/8:ℝ))^(17/32:ℝ) :=
      mul_nonneg r1 (rpow_nonneg m9 _)
    have prod := mul_le_mul (mul_le_mul (mul_le_mul smallC Wq
       (rpow_nonneg (Nat.cast_nonneg q) _) m8) Wt
       (rpow_nonneg (Nat.cast_nonneg T) _) r1) phi (Nat.cast_nonneg _) r2
    apply prod.trans
    rw [←rpow_mul M0.le,←rpow_mul M0.le,←rpow_add M0,←rpow_add M0,←rpow_add M0]
    exact rpow_le_rpow_of_exponent_le M1r (by norm_num)
  have e : (M:ℝ)^(7/8:ℝ)≤exp (-workScale N/32)*(M:ℝ)^(15/16:ℝ) := by
    rw [rpow_def_of_pos M0,rpow_def_of_pos M0,←exp_add,exp_le_exp]
    linarith only [LM]
  exact left.trans (e.trans (mul_le_mul_of_nonneg_left (num q p pp cp cond) (exp_pos _).le))

end PrintedAuxiliaryNumeratorScale
#print axioms PrintedAuxiliaryNumeratorScale.relative
