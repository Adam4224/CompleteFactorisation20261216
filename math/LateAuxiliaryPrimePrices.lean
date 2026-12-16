module

public import LateAuxiliaryRootLaw
public import SamplingPrimeRootFlat
public import PhysicalRootGuardPrice
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Reserve for the normalized root likelihood and setup
guard at the exact generated auxiliary degree and largest incoming modulus. -/
noncomputable section
namespace LateAuxiliaryPrimePrices

open Filter Real FifthOwnRationalPopulation FifthWindowCase IntegerInputScales
open LateAuxiliarySchedule AuxiliaryPrintedScales
open OriginalSignedRootTape FifthIncoming
open private slotOverhead from OriginalPhysicalSetupPool
open scoped Classical Topology
set_option maxHeartbeats 3800000
set_option maxRecDepth 14500

theorem actual {j : ℕ} (late : 12≤j) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ q : ℕ,0<q → q≤alphabet mainD 2048 N →
    let σ := (noise N:ℝ)
    64≤N.size ∧ fieldDegree j N≤N.size ∧ q≤2^N.size ∧ q≤2^topBits N ∧
    (q:ℝ)≤exp ((N.size:ℝ)^2) ∧ 2≤σ/q ∧
    K*H N+log (1024*((fieldDegree j N:ℝ)+1))≤Real.pi*(σ/q)^2 ∧
    PhysicalAcceptedMoments.debit N (noise N) N.size q (PhysicalRootGuardPrice.Y N)≤exp (-(K*H N)) := by
  have b := (alphabetScale mainD 2048 (by norm_num [mainD]) (by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (2048:ℝ)<2049))
  filter_upwards [AuxiliaryPhysicalPair.noiseDominates 1 (K+2050) (by norm_num) (by linarith only [kp]),
    b,mainRanges,slotOverhead,scaleTop.eventually_ge_atTop 4100,
    timeTop.eventually_ge_atTop (max 1 (log 1024)),LateAuxiliaryRootLaw.guards late,
    PhysicalRootGuardPrice.aux K 2049 kp (by norm_num)] with N native band range bits big large root fees
  intro q qp qc σ
  obtain ⟨jl,nd,qj,flat,_phase⟩:=root q qp qc
  have h1 := (le_max_left _ _).trans large
  have h0 := (by norm_num : (0:ℝ)<1).trans_le h1
  have log1024 : log (1024:ℝ)≤H N := (le_max_right _ _).trans large
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have sr : 0<σ := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qlog := (log_le_log qr (Nat.cast_le.mpr qc)).trans ((div_lt_iff₀ h0).mp band).le
  have dn : (fieldDegree j N:ℝ)≤N.size := Nat.cast_le.mpr nd
  have ratio : exp ((K+1)*H N)≤σ/q := (le_log_iff_exp_le (div_pos sr qr)).mp (by
    rw [log_div sr.ne' qr.ne']
    linarith only [native.1,qlog])
  have bound : log ((fieldDegree j N:ℝ)+1)≤H N :=
    (log_le_iff_le_exp (by positivity)).mpr (by linarith only [bits,dn])
  have squared := pow_le_pow_left₀ (exp_pos ((K+1)*H N)).le ratio 2
  rw [←exp_nat_mul] at squared
  push_cast at squared
  have plus := add_one_le_exp (2*((K+1)*H N))
  have pi := le_mul_of_one_le_left (sq_nonneg (σ/q)) (by linarith only [Real.pi_gt_three] : (1:ℝ)≤Real.pi)
  have wh : 4100*H N≤workScale N := mul_le_mul_of_nonneg_right big h0.le
  have room : log (q:ℝ)≤log ((2^topBits N:ℕ):ℝ) := by
    push_cast
    rw [log_pow]
    linarith only [wh,range.1,qlog,h0.le]
  have top : q≤2^topBits N := by
    have h : (q:ℝ)≤((2^topBits N:ℕ):ℝ) :=
      (log_le_log_iff qr (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp room
    exact_mod_cast h
  have qsize : (q:ℝ)≤exp ((N.size:ℝ)^2) := by
    have j1 : 1≤(N.size:ℝ) := Nat.one_le_cast.mpr ((by decide : 1≤64).trans jl)
    have y : log (q:ℝ)≤log ((2^N.size:ℕ):ℝ) := log_le_log qr (Nat.cast_le.mpr qj)
    push_cast at y
    rw [log_pow] at y
    have lg : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    apply (log_le_iff_le_exp qr).mp
    have w := mul_le_of_le_one_right (Nat.cast_nonneg N.size : (0:ℝ)≤N.size) lg
    exact y.trans (w.trans (le_self_pow₀ j1 (by decide : (2:ℕ)≠0)))
  refine ⟨jl,nd,qj,top,qsize,flat,?_,fees q qp qlog⟩
  rw [log_mul (by norm_num) (by positivity)]
  nlinarith only [log1024,bound,plus,squared,pi,mul_nonneg kp.le h0.le]

theorem finiteFlat {j : ℕ} (late : 12≤j) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ (n q Q r : ℕ) [Fact q.Prime],
    n+2=fieldDegree j N → 2<q → q≤alphabet mainD 2048 N →
    ∀ (f : FieldIncidences.Form (n+2)) (a : ZMod q),admissible q Q r a →
    |(q:ℝ)*finiteMass N.size (noise N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f a)-1|≤
      exp (-(K*H N)) := by
  filter_upwards [actual late K kp,precisionRate K kp.le,geometry,timeTop.eventually_gt_atTop 0] with N room prec geo hp
  intro n q Q r qp dn q2 qc f a ad
  have qpos := (Fact.out : q.Prime).pos
  obtain ⟨large,sz,bits,_top,_imax,flat,width,_fee⟩:=room q qpos qc
  rw [←dn] at width sz
  have test:=SamplingPrimeRootFlat.affine f a q2 ad large (Nat.pow_pos (by decide)) sz flat (mul_nonneg kp.le hp.le) width
  let δ:=exp (-(K*H N))
  have δ0 := exp_pos (-(K*H N))
  have δ1 : δ≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kp.le hp.le))
  have de := prec q qpos bits δ (by simp only [δ,neg_mul,le_refl])
  have B0 : 0≤B N:=by unfold B;positivity
  have rate : (D N)^(-8*B N)≤1:=rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have ss : δ^2≤δ:=by rw [pow_two];exact mul_le_of_le_one_left δ0.le δ1
  have budget : 16*(q:ℝ)*exp (-(N.size:ℝ)^10) ≤ δ :=
    de.trans ((mul_le_of_le_one_right (sq_nonneg δ) rate).trans ss)
  have nn := mul_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q) (exp_pos (-(N.size:ℝ)^10)).le
  exact test.trans (by dsimp only [δ] at budget ⊢; linarith only [budget,δ0.le,nn])

end LateAuxiliaryPrimePrices
#print axioms LateAuxiliaryPrimePrices.finiteFlat
