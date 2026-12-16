module

public import BitYSparseBuild
public import BitPublicResidentField
public import PhysicalProbePrecisionBound
public import PhysicalProbeSourceLaw
import all BitPublicPivotCursor

@[expose] public section

/-! The actual public family inherits true proposal heights and printed
probe counts. The prime-width bound uses membership of the returned
probe in its trial band, so it needs no separation assumption. -/
namespace BitYSparse
open Filter Real IntegerInputScales
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (Family FieldSlot slotID)
open LateAuxiliarySchedule (base fieldDegree)
open FifthWindowCase (mainDegree)
open ReachedEveryProbeTable (family pages caps)
open RoughReachedSetupData (ProbeNumbers numbers numbers_exact)
open BitFlagScan (Meter walk read field)
open private withMetadata_value from BitPublicPivotCursor
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

theorem geometry_data {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (i : FieldSlot N.size),
      2*(levels n m i+2)≤N.size ∧ (∀ j,((D.P i).form j).natAbs≤N) := by
  have late' : 12≤k := by omega
  filter_upwards [LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le]
      with N hm ha dm da
  intro inst n m dn du D i
  cases i with
  | none =>
    refine ⟨?_,hm n dn D.main D.large D.env D.z.val D.z.property⟩
    change 2*(n+2)≤N.size
    rw [dn]
    exact dm
  | some l =>
    refine ⟨?_,ha m du D.auxSeed D.positiveBits D.auxEnv (D.aux l).val (D.aux l).property⟩
    change 2*(m+2)≤N.size
    rw [du]
    exact da

theorem resident_eq {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
    (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    BitPublicResidentField.family D out a known = family D out := by
  rw [BitPublicResidentField.prepared_family D out a known rh grh []]
  have count : (fun i=>(a i).count)=(family D out).probeCount :=
    funext (fun i=>(congrArg ProbeNumbers.count (known i)).trans (numbers_exact (D.P i) _).2.2.2.2.1)
  have bad : (fun i=>(a i).bad)=(family D out).bad :=
    funext (fun i=>(congrArg ProbeNumbers.bad (known i)).trans (numbers_exact (D.P i) _).1)
  exact withMetadata_value (family D out) _ _ count bad

theorem row_quota {k : ℕ} (late : 15≤k) {δ : ℝ} (pos : 0<δ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (out : D.Probes),
      (((caps D out).rows:ℝ) ≤ exp ((base k+δ)*H N)) ∧
      ∀ (a : FieldSlot N.size→ProbeNumbers),
        (∀ i,a i=numbers (D.P i) (LateUniformProbeFamily.width N)) →
        BitPublicSparseReserve.markWidthWith k N n m a ≤ N.size+3 := by
  have late' : 12≤k := by omega
  have positive : 0<base k := lt_of_lt_of_le (by norm_num) (LateAuxiliarySchedule.baseRange late').1
  filter_upwards [geometry_data late, LatePrivateColumnBudget.sized late' 10 _ (half_pos pos),
    constant_rate (half_pos pos) (by norm_num : (0:ℝ)<16),
    outer_width (show 0<base k+δ/2 by positivity)] with N geom paid extra bound
  intro inst n m dn du D out
  have g := geom n m dn du D
  have metaBound := NativeProbeActualMetadata.actual_from_height (family D out) D.large le_rfl
    (fun i=>(g i).1) (fun i=>(g i).2) (fun _=>rfl) (fun _=>rfl)
  have h : (pages D out:ℝ)≤exp ((base k+δ/2)*H N) := paid _ _ metaBound
  constructor
  · have eight := KalaiExactCoin.block_bounds (8*pages D out)
      (Nat.mul_pos (by decide) (LatePrivateColumnBudget.positive _ _))
    have rows : (caps D out).rows < 16*pages D out := eight.2.trans_eq (by ring)
    apply (Nat.cast_le.mpr rows.le).trans
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply (mul_le_mul extra h (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
    rw [←exp_add]; congr 1; ring
  · intro a ok
    rw [BitPublicSparseReserve.markWidthWith,BitPrivateInitializedSlot.columns_eq
      (Nat.pos_of_ne_zero (NeZero.ne N)) D out a ok]
    have pg : pages D out≤2^N.size := by exact_mod_cast h.trans bound
    apply Nat.clog_le_of_le_pow
    rw [pow_add, mul_comm (2^N.size)]
    exact Nat.mul_le_mul_left 8 pg

theorem walk_bits {α : Type} (f : α→Meter) (xs : List α) (n u : ℕ)
    (len : xs.length ≤ n) (h : ∀ x∈xs,(f x).bits ≤ u) :
    (walk f xs).bits ≤ n*(u+1)+1 := by
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)
  induction xs with
  | nil => simp [walk,BitFlagScan.read]
  | cons x xs ih =>
    change (f x).bits+(walk f xs).bits+1 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    have rest := ih ((Nat.le_succ _).trans len) (fun y hy=>h y (List.mem_cons_of_mem x hy))
    have head := h x List.mem_cons_self
    omega

def field_bits (b : ℕ) :=
  ((b+1)+(b^3+1+1)+1)+
    ((b^8+1)+((b^8*((b^7)^8+1+1+1)+1)+((b+1)*(b+1+1)+1)+1)+1)+1

theorem field_price {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (out : D.Probes) (i : FieldSlot N.size),
      (field (family D out) i).bits ≤ field_bits N.size := by
  filter_upwards [geometry_data late] with N geom
  intro inst n m dn du D out i
  obtain ⟨dh,coeff⟩ := geom n m dn du D i
  have d : levels n m i+2≤N.size := by omega
  have sl : (slotID i).size ≤ N.size := by
    apply (self_size _).trans
    cases i with
    | none => exact Nat.zero_le _
    | some j => exact j.isLt
  have bad : ((family D out).bad i).natAbs.size ≤ N.size^3+1 := by
    have h := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size (D.P i) D.large d coeff)
    rw [Nat.size_pow] at h
    exact h
  have cnt : (family D out).probeCount i≤N.size^8 :=
    PhysicalProbeSourceLaw.singleCap (D.P i) D.large dh coeff
  have prec := PhysicalProbePrecisionBound.precisionBound (D.P i) (LateUniformProbeFamily.width N)
    D.large dh coeff le_rfl
  have primes (j : (family D out).Probe i) :
      ((family D out).probes i j).p.size ≤ (N.size^7)^8+1 := by
    have upper := (Finset.mem_Ioc.mp (NativePhysicalPrepared.probe_band (D.P i)
      (LateUniformProbeFamily.drawn D.P out i j))).2
    have h := Nat.size_le_size upper
    rw [ProbePrintedWindow.xNat,Nat.size_pow] at h
    exact h.trans (Nat.add_le_add_right (Nat.pow_le_pow_left prec 8) 1)
  have probes := walk_bits (fun j=>read ((family D out).probes i j).p) (List.finRange _) (N.size^8)
    ((N.size^7)^8+1+1) (by rw [List.length_finRange]; exact cnt)
    (fun j _=>Nat.add_le_add_right (primes j) 1)
  have co := walk_bits (fun j=>read (((family D out).proposal i).form j).natAbs) (List.finRange _)
    (N.size+1) (N.size+1) (by rw [List.length_finRange]; exact Nat.add_le_add_right d 1)
    (fun j _=>Nat.add_le_add_right (Nat.size_le_size (coeff j)) 1)
  have sz := (self_size _).trans cnt
  simp only [field,BitFlagScan.join,BitFlagScan.read,field_bits] at probes co ⊢
  gcongr

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.field_price
set_option linter.hashCommand false in
#print axioms BitYSparse.row_quota
