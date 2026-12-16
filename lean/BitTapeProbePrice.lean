module

public import BitYCallbackHeader
public import BitYBackendRate

@[expose] public section

/-! Keep the factorial envelope of the single-field calculation before
rounding to exponent 1/2. The factor of four for physical prefix parsing
then fits even at the limiting auxiliary degree. -/
noncomputable section
namespace BitTape.Probe
open BitYProbe BitYProbeCount BitYCost BitXCode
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

set_option maxHeartbeats 3900000
set_option maxRecDepth 24000

open LateAuxiliarySchedule (base du)
open BitYBackend (Rate)
open BitYFamily

def cap (k K q N : ℕ) := K*(N.size+1)^q*max (mainDegree N).factorial (fieldDegree k N).factorial

theorem cap_rate {X : ℕ → Type} {k : ℕ} (late : 15≤k) (K q : ℕ) :
    Rate (X:=X) (base k / 2) (fun N _ => cap k K q N) := by
  have low : (95/100:ℝ) ≤ base k := (LateAuxiliarySchedule.baseRange (by omega)).1
  obtain ⟨pos,gap⟩ := aux_rate (k:=k) (by omega)
  refine ⟨by linarith, fun η hp => ?_⟩
  have g : du k/3 < base k/2+η := by unfold du;linarith
  have h : (83/100:ℝ)/3 < base k/2+η := by linarith
  filter_upwards [factorial_poly pos (by linarith only [gap]) g K q,
    factorial_poly (by norm_num : (0:ℝ)<83/100) (by norm_num) h K q] with N u v
  intro _
  unfold cap
  rcases le_total (mainDegree N).factorial (fieldDegree k N).factorial with a|a
  · rw [max_eq_right a]
    exact u
  · rw [max_eq_left a]
    exact v

theorem resident_visits {k : ℕ} (late : 15 ≤ k) (C p D₀ q₀ L j : ℕ) :
    ∃ K q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (A : ℕ)
      (F : (i : FieldSlot N.size) → FieldIncidences.Form (levels n m i+2))
      (a : FieldSlot N.size → ProbeNumbers)
      (same : ∀ i,F i=(D.P i).form)
      (cert : ∀ i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
      (ok : Correct) (d p' f y : T),
      A ≤ C*(N.size+1)^p →
      Resident D.P F same a cert ok A d p' f y (L*(N.size+1)^j) (D₀*(N.size+1)^q₀) →
      ∀ (ρ : T) (bits : List Bool), ∃ v z,
        Within (driver reportProgram) (env reportProgram ρ N N.size d p' f y A bits) v z ∧
        RRun (Lookups (Q D.P) (access N.size+15))
          (BitProbePaidCursor.family D.P F same a cert ok A bits) v ∧
        z ≤ cap k K q N := by
  have late' : 12≤k := by omega
  obtain ⟨V,r,fees⟩ := price_poly C p 220 D₀ q₀
  obtain ⟨W,s,source⟩ := field_poly C p
  let poly := fun (c i : ℕ) (N : ℕ) => c*(N.size+1)^i
  have hpoly (c i : ℕ) : Poly Nat.size (poly c i) := ⟨c,i,fun _ => le_rfl⟩
  obtain ⟨K,q,co⟩ := coarse_poly (hpoly L j) (hpoly V r) (hpoly W s)
  refine ⟨K,q,?_⟩
  filter_upwards [LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le] with N hm ha dm da
  intro inst n m dn du D A F a same cert ok d p f y addr resident ρ bits
  let t := max (mainDegree N).factorial (fieldDegree k N).factorial
  have ht : 1≤t := le_trans (Nat.factorial_pos _) (le_max_left _ _)
  have both (i : FieldSlot N.size) :
      fieldPrice N (levels n m i) A (F i) (a i) 220 (D₀*(N.size+1)^q₀) ≤ poly V r N*t ∧
      fieldCap A N (F i) (a i) ≤ poly W s N*t := by
    have dh : 2*(levels n m i+2)≤N.size := by
      cases i with
      | none => change 2*(n+2)≤N.size; rw [dn]; exact dm
      | some j => change 2*(m+2)≤N.size; rw [du]; exact da
    have coeff : ∀ j,((D.P i).form j).natAbs≤N := by
      intro j
      cases i with
      | none => exact hm n dn D.main D.large D.env D.z.val D.z.property j
      | some l => exact ha m du D.auxSeed D.positiveBits D.auxEnv (D.aux l).val (D.aux l).property j
    have small : (levels n m i+2).factorial ≤ t := by
      cases i with
      | none => change (n+2).factorial≤t; rw [dn]; exact le_max_left _ _
      | some j => change (m+2).factorial≤t; rw [du]; exact le_max_right _ _
    exact ⟨(fees (D.P i) _ _ _ _ addr D.large dh coeff le_rfl (same i) (cert i)).trans
      (Nat.mul_le_mul_left _ small),
      (source (D.P i) _ _ _ _ addr D.large dh coeff le_rfl (same i) (cert i)).trans
      (Nat.mul_le_mul_left _ small)⟩
  obtain ⟨v,hv,rel⟩ := run D.P F same a cert ok A resident (fun i => (both i).1)
    (fun i => (both i).2) ρ bits
  exact ⟨v,_,hv,rel,(full_le N _ (poly V r N) (poly W s N) t ht).trans
    (Nat.mul_le_mul_right _ (co N))⟩

open LateUniformProbeFamily (width)
theorem table_visits (installed : reportProgram=reportCode)
    {k : ℕ} (late : 15≤k) (C p D₀ q₀ L j : ℕ) :
    ∃ K q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (A : ℕ)
      (F : (i : FieldSlot N.size) → FieldIncidences.Form (levels n m i+2))
      (a : FieldSlot N.size → ProbeNumbers)
      (same : ∀ i,F i=(D.P i).form)
      (cert : ∀ i,a i=numbers (D.P i) (width N))
      (ok : Correct) (d p' f y : T),
      A ≤ C*(N.size+1)^p →
      Tables F a d p' f y (L*(N.size+1)^j) (D₀*(N.size+1)^q₀) →
      ∀ (ρ : T) (bits : List Bool), ∃ v z,
        Within (driver reportProgram) (env reportProgram ρ N N.size d p' f y A bits) v z ∧
        RRun (Lookups (Q D.P) (access N.size+15))
          (BitProbePaidCursor.family D.P F same a cert ok A bits) v ∧
        z ≤ cap k K q N := by
  obtain ⟨V,t,fees⟩ := receipt_poly C p D₀ q₀
  have late' : 12≤k := by omega
  obtain ⟨K,q,h⟩ := resident_visits late C p V t L j
  refine ⟨K,q,?_⟩
  filter_upwards [h,
    LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le]
    with N bound hm ha dm da
  intro inst n m dn du D A F a same cert ok d p f y addr tables
  have coeff (i : FieldSlot N.size) : ∀ j, ((D.P i).form j).natAbs≤N := by
    intro j
    cases i with
    | none => exact hm n dn D.main D.large D.env D.z.val D.z.property j
    | some l => exact ha m du D.auxSeed D.positiveBits D.auxEnv (D.aux l).val (D.aux l).property j
  apply bound n m dn du D A F a same cert ok d p f y addr
  apply resident D.P F same a cert ok A installed tables coeff
  intro i
  have dh : 2*(levels n m i+2)≤N.size := by
    cases i with
    | none => change 2*(n+2)≤N.size; rw [dn]; exact dm
    | some _ => change 2*(m+2)≤N.size; rw [du]; exact da
  have ht : (a i).precision ≤ N.size^7 := by
    rw [cert i]
    obtain ⟨_,_,_,prec,_,_⟩ := RoughReachedSetupData.numbers_exact (D.P i) (width N)
    exact prec.le.trans (PhysicalProbePrecisionBound.precisionBound (D.P i) (width N)
      D.large dh (coeff i) le_rfl)
  exact fees _ _ _ _ _ _ (by omega) ht addr le_rfl le_rfl


open BitYSetup
open RoughFieldProbeComposition (Records)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)

theorem reached_visits
    {k : ℕ} (late : 15≤k)  :
    ∃ K q : ℕ, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (p : Records n m) (size : p.2.length=N.size)
      (same : ∀ i, recordForm p size i=(D.P i).form)
      (ok : Correct) (bits : List Bool) (r ρ : T),
      Assembled n m p r →
      ∃ v z, Within (driver reportProgram) (ctx N n m r ρ 0 bits) v z ∧
        RRun (Lookups (Q D.P) (access N.size+15)) (probed size same ok 0 bits) v ∧
        Installed p size r (cost N n m N.size (250*(N.size+1)^2)) (250*(N.size+1)^2) ∧
        z ≤ cap k K q N := by
  obtain ⟨L,j,lim⟩ := cost_poly 250 2
  have late' : 12≤k := by omega
  obtain ⟨K,q,h⟩ := table_visits rfl late 1 0 250 2 L j
  refine ⟨K,q,?_⟩
  filter_upwards [h,
    LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le]
    with N bound hm ha dm da
  intro inst n m dn du D p size same ok bits r ρ seen
  have coeff (i : FieldSlot N.size) : ∀ j, (recordForm p size i j).natAbs.size ≤ N.size := by
    intro j
    apply Nat.size_le_size
    rw [same i]
    cases i with
    | none => exact hm n dn D.main D.large D.env D.z.val D.z.property j
    | some l => exact ha m du D.auxSeed D.positiveBits D.auxEnv (D.aux l).val (D.aux l).property j
  change 2*mainDegree N≤N.size at dm
  change 2*fieldDegree k N≤N.size at da
  rw [← dn] at dm
  rw [← du] at da
  have priced := (assembled (b:=N.size) (n:=n) (m:=m) (by omega) (by omega) seen).2
  have tab := tables (from_rows priced) coeff (lim N n m (by omega) (by omega))
  let F := recordForm p size
  let a := cache N F (width N)
  let cert := BitPrivateInitializedSlot.cache_eq D.P F same (width N)
  let s := σ N n m r
  obtain ⟨v,z,run,hv,le⟩ := bound n m dn du D 0 F a same cert ok
    (.pair degree s) (.pair absent s) (.pair form s) (.pair metadata s) (Nat.zero_le _) tab ρ bits
  exact ⟨v,z,run,hv,tables (from_rows priced) coeff le_rfl,le⟩


end BitTape.Probe
#print axioms BitTape.Probe.reached_visits
#print axioms BitTape.Probe.cap_rate
