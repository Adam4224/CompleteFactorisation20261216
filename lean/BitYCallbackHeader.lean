module

public import BitYRowsRate

@[expose] public section

/-! Retain the exact family evaluation and the installed table bounds
when passing from probe receipts to a private call. -/
namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)

open Filter IntegerInputScales
open LateAuxiliarySchedule (fieldDegree)
open FifthWindowCase (mainDegree)

theorem reached_rate
    {k : ℕ} (late : 15≤k)  :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (p : Records n m) (size : p.2.length=N.size)
      (same : ∀ i, recordForm p size i=(D.P i).form)
      (ok : Correct) (bits : List Bool) (r ρ : T),
      Produced k N n m p r →
      ∃ v z, Within (driver reportProgram) (ctx N n m r ρ 0 bits) v z ∧
        RRun (Lookups (Q D.P) (access N.size+15)) (probed size same ok 0 bits) v ∧
        Installed p size r (cost N n m N.size (250*(N.size+1)^2)) (250*(N.size+1)^2) ∧
        (z:ℝ) ≤ Real.exp ((1/2)*H N) := by
  obtain ⟨L,j,lim⟩ := cost_poly 250 2
  have late' : 12≤k := by omega
  filter_upwards [family_rate rfl late 1 0 250 2 L j,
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
  have priced := (assembled (b:=N.size) (n:=n) (m:=m) (by omega) (by omega) (produced seen)).2
  have tab := tables (from_rows priced) coeff (lim N n m (by omega) (by omega))
  let F := recordForm p size
  let a := cache N F (width N)
  let cert := BitPrivateInitializedSlot.cache_eq D.P F same (width N)
  let s := σ N n m r
  obtain ⟨v,z,run,hv,le⟩ := bound n m dn du D 0 F a same cert ok
    (.pair degree s) (.pair absent s) (.pair form s) (.pair metadata s) (Nat.zero_le _) tab ρ bits
  exact ⟨v,z,run,hv,tables (from_rows priced) coeff le_rfl,le⟩

end
end BitYSetup
#print axioms BitYSetup.reached_rate
