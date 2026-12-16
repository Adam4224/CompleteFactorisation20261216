module

public import BitYProbeEntry
public import BitYProbeFactorial
public import BitChargedSetup

@[expose] public section

/-! Uniformly bound the entire paid probe family for each admitted setup.
This bound includes failures and applies to every finite bit string. -/
namespace BitYProbe
open Filter IntegerInputScales
open BitProbePaidCursor (fieldCap)
open LateOpenedFamilyBudget (levels)
open LateOpenedFieldColumns (Seed)
open LateOpenedProbePayoff (Data)
open LateAuxiliarySchedule (fieldDegree fieldHeight)
open FifthWindowCase (mainDegree)
open FifthIncomingNormalization (M)
open FifthIncoming (envSize)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitDenseSeededWatchdog (exactForm known)

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem sum_fields {b K q t : ℕ} (ht : 1 ≤ t) (f : FieldSlot b → ℕ)
    (h : ∀ i, f i ≤ K*(b+1)^q*t) :
    (∑ i, f i)+b+2 ≤ (K+2)*(b+1)^(q+1)*t := by
  have step : b+1 ≤ (b+1)^(q+1)*t := by
    rw [pow_succ]
    have p : 1 ≤ (b+1)^q := Nat.one_le_pow _ _ (by omega)
    exact (Nat.le_mul_of_pos_left _ p).trans (Nat.le_mul_of_pos_right _ ht)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>h i)
  simp only [Finset.sum_const,Finset.card_univ,FieldSlot,Fintype.card_option,Fintype.card_fin,
    smul_eq_mul] at sum
  calc
    _ ≤ (b+1)*(K*(b+1)^q*t) + 2*((b+1)^(q+1)*t) := by
      rw [add_assoc]
      exact Nat.add_le_add sum (by omega)
    _ = _ := by ring

theorem family_cap {k : ℕ} (late : 15≤k) (C p : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (A : ℕ)
      (F : (i : FieldSlot N.size) → FieldIncidences.Form (levels n m i+2))
      (a : FieldSlot N.size → ProbeNumbers),
      A ≤ C*(N.size+1)^p → (∀ i,F i=(D.P i).form) →
      (∀ i,a i=numbers (D.P i) (LateUniformProbeFamily.width N)) →
      (((∑ i, fieldCap A N (F i) (a i))+N.size+2 : ℕ):ℝ) ≤ Real.exp ((1/2)*H N) := by
  have late' : 12≤k := by omega
  obtain ⟨K,q,price⟩ := field_poly C p
  obtain ⟨pos,gap⟩ := aux_rate late'
  filter_upwards [LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le,
    factorial_poly (by norm_num : (0:ℝ)<83/100) (by norm_num) (by norm_num : (83/100:ℝ)/3<1/2)
      (K+2) (q+1),
    factorial_poly pos (by linarith only [gap]) gap (K+2) (q+1)] with N hm ha dm da fm fa
  intro inst n m dn du D A F a addr same cert
  let t := max (mainDegree N).factorial (fieldDegree k N).factorial
  have ht : 1≤t := le_trans (Nat.factorial_pos _) (le_max_left _ _)
  have bound : (((K+2)*(N.size+1)^(q+1)*t : ℕ):ℝ) ≤ Real.exp ((1/2)*H N) := by
    unfold t
    rcases le_total (mainDegree N).factorial (fieldDegree k N).factorial with he | he
    · rw [max_eq_right he]
      exact fa
    · rw [max_eq_left he]
      exact fm
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply sum_fields ht (fun i=>fieldCap A N (F i) (a i))
  intro i
  have dh : 2*(levels n m i+2)≤N.size := by
    cases i with
    | none => change 2*(n+2)≤N.size; rw [dn]; exact dm
    | some j => change 2*(m+2)≤N.size; rw [du]; exact da
  have coeff : ∀ j,((D.P i).form j).natAbs≤N := by
    intro j
    cases i with
    | none => exact hm n dn D.main D.large D.env D.z.val D.z.property j
    | some l => exact ha m du D.auxSeed D.positiveBits D.auxEnv (D.aux l).val (D.aux l).property j
  refine (price (D.P i) _ _ _ _ addr D.large dh coeff le_rfl (same i) (cert i)).trans ?_
  apply Nat.mul_le_mul_left
  cases i with
  | none => change (n+2).factorial≤t; rw [dn]; exact le_max_left _ _
  | some j => change (m+2).factorial≤t; rw [du]; exact le_max_right _ _

theorem charged {k : ℕ} (late : 15≤k) (C p : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
      (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
      (widths : ∀ i : FieldSlot N.size, NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)
      (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (z : RoughFieldProbeComposition.Records n m)
      (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool z)
      (A : ℕ) (tape : List Bool) (next : BitDenseSeededWatchdog.Runtime
        (RoughSourcedProbeCursor.data S T large jp env pool widths z ok)
        (Option (ReachedVerifiedFactorOutput.Factor N) × List Bool)),
      A ≤ C*(N.size+1)^p →
      ((BitChargedSetup.charged S T large jp env pool widths rh grh z ok A tape next).2:ℝ)
        ≤ Real.exp ((1/2)*H N) := by
  filter_upwards [family_cap late C p] with N h
  intro inst n m dn du S T large jp env pool widths rh grh z ok A tape next addr
  apply (Nat.cast_le.mpr (BitChargedSetup.charged_bound S T large jp env pool widths rh grh z ok A tape next)).trans
  exact h n m dn du (RoughSourcedProbeCursor.data S T large jp env pool widths z ok) A _ _ addr
    (exactForm S T large jp env pool widths z ok) (known S T large jp env pool widths z ok)

end BitYProbe
set_option linter.hashCommand false in
#print axioms BitYProbe.charged
