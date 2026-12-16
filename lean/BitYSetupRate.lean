module

public import BitYSetupCalls

@[expose] public section

/-! Price of the actual setup body including dispatch, the family driver,
all record and metadata lookups, and the continuation only on success. -/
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

theorem rate (installed : reportProgram=reportCode)
    {k : ℕ} (late : 15≤k) (C p₀ D₀ q₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (p : Records n m) (size : p.2.length=N.size)
      (same : ∀ i, recordForm p size i=(D.P i).form) (aux : ∃ fs,D.auxResult=.row fs)
      (next : Runtime D (Option (Factor N) × List Bool))
      (ok : Correct) (A : ℕ) (bits : List Bool) (r t ρ : T) (B : ℕ),
      A ≤ C*(N.size+1)^p₀ →
      Layout N n m r A bits t ρ →
      PricedRows n m (D₀*(N.size+1)^q₀) p r →
      Continue size same aux next ok A bits r t B →
      ∃ v z, Within body ρ v (z+(N.size+2)^BitYSeed.exp sizeFast+1000+B) ∧
        RCharge N (post (probed size same ok A bits) (runNext size same aux next)) v ∧
        (z:ℝ) ≤ Real.exp ((1/2)*H N) := by
  obtain ⟨L,j,lim⟩ := cost_poly D₀ q₀
  have late' : 12≤k := by omega
  filter_upwards [family_rate installed late C p₀ D₀ q₀ L j,
    LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le]
    with N bound hm ha dm da
  intro inst n m dn du D p size same aux next ok A bits r t ρ B addr layout priced tail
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
  have tab := tables (from_rows priced) coeff (lim N n m (by omega) (by omega))
  let F := recordForm p size
  let a := cache N F (width N)
  let cert := BitPrivateInitializedSlot.cache_eq D.P F same (width N)
  let s := σ N n m r
  obtain ⟨v,z,run,hv,le⟩ := bound n m dn du D A F a same cert ok
    (.pair degree s) (.pair absent s) (.pair form s) (.pair metadata s) addr tab ρ bits
  obtain ⟨y,hy,rel⟩ := compose layout tail run hv
  exact ⟨y,z,hy,rel,le⟩

end
end BitYSetup
#print axioms BitYSetup.rate
