module

public import SamplingPrimeRootFlat
public import NativeAuxiliaryAcceptedGuards
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Relative likelihood on the actual auxiliary coefficient
tape. The large intermediate cutoff is allowed all the way to its
printed integer endpoint. -/
noncomputable section
namespace SamplingPrimeAuxRootFlat

open Filter Real FifthOwnRationalPopulation FifthWindowCase IntegerInputScales
open AuxiliaryPrintedScales AuxiliaryPrintedProfile
open OriginalSignedRootTape FifthIncoming
open private slotOverhead from OriginalPhysicalSetupPool
open scoped Classical Topology
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000

theorem prices (K : ℝ) (k0 : 0≤K) : ∀ᶠ N : ℕ in atTop,∀ q : ℕ,0<q →
    q≤alphabet mainD 2048 N →
    let σ := (noise N:ℝ)
    2≤σ/q ∧ K*H N+log (1024*((ActualFieldDegree.degree d N:ℝ)+1))≤Real.pi*(σ/q)^2 ∧
    q≤2^N.size := by
  filter_upwards [AuxiliaryPhysicalPair.noiseDominates 1 (K+2050) (by norm_num) (by linarith only [k0]),
    (alphabetScale mainD 2048 constants.2.2.1 (by norm_num)).eventually (gt_mem_nhds (by norm_num : (2048:ℝ)<2049)),
    mainRanges,slotOverhead,scaleTop.eventually_ge_atTop 4100,
    timeTop.eventually_ge_atTop (max 1 (log 1024)),
    NativeProbeActualMetadata.degree_half_eventually constants.1.le] with N native band range bits big large size
  intro q qp qc σ
  have h1 := (le_max_left _ _).trans large
  have h0 := (by norm_num : (0:ℝ)<1).trans_le h1
  have cutoff : log (1024:ℝ)≤H N := (le_max_right _ _).trans large
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have sr : 0<σ := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qlog := (log_le_log qr (Nat.cast_le.mpr qc)).trans ((div_lt_iff₀ h0).mp band).le
  have per : (ActualFieldDegree.degree d N:ℝ)≤N.size := by
    exact_mod_cast (show ActualFieldDegree.degree d N≤N.size by omega)
  have ratio : exp ((K+1)*H N)≤σ/q := (le_log_iff_exp_le (div_pos sr qr)).mp (by
    rw [log_div sr.ne' qr.ne']
    linarith only [native.1,qlog])
  have first := add_one_le_exp ((K+1)*H N)
  have twice : 2≤σ/q := by nlinarith only [first,ratio,h1,mul_nonneg k0 h0.le]
  have bound : log ((ActualFieldDegree.degree d N:ℝ)+1)≤H N :=
    (log_le_iff_le_exp (by positivity)).mpr (by linarith only [bits,per])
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
  have uR : (q:ℝ)≤((2^topBits N:ℕ):ℝ) :=
    (log_le_log_iff qr (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp room
  have u : q≤2^topBits N := by exact_mod_cast uR
  have top : topBits N≤N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  refine ⟨twice,?_,u.trans (Nat.pow_le_pow_right (by decide) top)⟩
  rw [log_mul (by norm_num) (by positivity)]
  nlinarith only [cutoff,bound,plus,squared,pi,mul_nonneg k0 h0.le]

theorem actual (K : ℝ) (k0 : 0≤K) : ∀ᶠ N : ℕ in atTop,
    ∀ (n q Q r : ℕ) [Fact q.Prime],n+2=ActualFieldDegree.degree d N → 2<q →
    q≤alphabet mainD 2048 N →
    ∀ (f : FieldIncidences.Form (n+2)) (a : ZMod q),admissible q Q r a →
    |(q:ℝ)*finiteMass N.size (noise N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f a)-1|≤
      exp (-(K*H N)) := by
  filter_upwards [prices K k0,precisionRate K k0,NativeProbeActualMetadata.degree_half_eventually constants.1.le,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,geometry,timeTop.eventually_gt_atTop 0]
    with N room prec size large geo hp
  intro n q Q r qp dn q2 qc f a ad
  have qpos := (Fact.out : q.Prime).pos
  obtain ⟨flat,width,bits⟩:=room q qpos qc
  rw [←dn] at width
  have dim : n+2≤N.size:=by omega
  have test:=SamplingPrimeRootFlat.affine f a q2 ad large (Nat.pow_pos (by decide)) dim flat (mul_nonneg k0 hp.le) width
  let δ:=exp (-(K*H N))
  have δ0 := exp_pos (-(K*H N))
  have δ1 : δ≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg k0 hp.le))
  have de := prec q qpos bits δ (by simp only [δ,neg_mul,le_refl])
  have B0 : 0≤B N:=by unfold B;positivity
  have rate : (D N)^(-8*B N)≤1:=rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have ss : δ^2≤δ:=by rw [pow_two];exact mul_le_of_le_one_left δ0.le δ1
  have budget : 16*(q:ℝ)*exp (-(N.size:ℝ)^10) ≤ δ :=
    de.trans ((mul_le_of_le_one_right (sq_nonneg δ) rate).trans ss)
  have nn := mul_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q) (exp_pos (-(N.size:ℝ)^10)).le
  exact test.trans (by dsimp only [δ] at budget ⊢; linarith only [budget,δ0.le,nn])

end SamplingPrimeAuxRootFlat
#print axioms SamplingPrimeAuxRootFlat.actual
