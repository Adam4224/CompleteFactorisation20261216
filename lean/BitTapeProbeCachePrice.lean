module

public import BitTapeProbeCacheGenerate

@[expose] public section

/-! The enumeration and the size of the new resident table have rate
zero. Reopening the transcript once pays the probe factorial rate. -/
noncomputable section
namespace BitTape.Probe.Cache
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYProbeCount (access)
open BitYFamily (slot Lookups)
open NativeMixedLedger (FieldSlot)
open TreeIO (width)
set_option maxHeartbeats 2200000
set_option maxRecDepth 38000
set_option synthInstance.maxSize 32000
variable {k N m b : ℕ}
open BitTape.PreHit
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open NativeProbeIdealField (Population count)
open NativeInitializedField (Proposal)
open BitXCode (residue)
open BitYFlag (PricedProbe)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
open Filter
variable {n w : ℕ} {P : Proposal N n}
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree_eq auxiliaryDegree_eq)
open BitYSetup (σ Assembled sizeFast Installed)
open BitTape.Opening (head parser reader record limit)
open NativeLiteralPrimeTest (correct)
open BitDenseSeededWatchdog (exactForm)
variable {u : List Bool}

open TreeIO (visits)
variable {X : ℕ → Type}

theorem price (late : 15≤k) : Rate (X:=X) 0 (fun N _ => cost k N) := by
  obtain ⟨L,j,h⟩ := BitYSetup.cost_poly 250 2
  have small := (Rate.c L).left (((Rate.bits (X:=X)).add (.c 1)).pow j)
  apply small.mono
  filter_upwards [NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ) ≤ 83/100),
    NativeProbeActualMetadata.degree_half_eventually
      (LateAuxiliaryExecutionArithmetic.auxDegree (j:=k) (by omega)).1.le] with N a d
  change 2*FifthWindowCase.mainDegree N ≤ N.size at a
  change 2*LateAuxiliarySchedule.fieldDegree k N ≤ N.size at d
  rw [←BitPublicAttempt.mainDegree_exact] at a
  rw [←BitPublicAttempt.auxiliaryDegree_exact] at d
  exact fun _ => h N _ _ (by omega) (by omega)

theorem access_rate {f : BitYBackend.Cost X} (h : Rate 0 f) :
    Rate 0 (fun N x => access (f N x)) :=
  h.left (((Rate.c 15).left h.size).add (.c 30))

theorem fill_rate {f g : BitYBackend.Cost X} (h : Rate 0 f) (l : Rate 0 g) :
    Rate 0 (fun N x => fee (f N x) (g N x)) :=
  (h.left ((l.add ((Rate.c 30).left h)).add (.c 40))).add (.c 7)

theorem bill_rate (late : 15≤k) : Rate (X:=X) 0 (fun N _ => bill N (cost k N)) := by
  have u := Rate.bits (X:=X)
  have t := fill_rate (u.pow 8) ((access_rate (u.pow 8)).add (.c 21))
  have a := (((access_rate u).add (price late)).add t).add (.c 60)
  exact (a.add (fill_rate u (a.add (.c 8)))).add (.c 40)

def volume (k K q N t : ℕ) :=
  40*(4*t+size k N+2)+40*(size k N+room N+1)+fuel k K q N (limit k N) t+40
def work (k K q N t : ℕ) := TreeIO.cubic producer (volume k K q N t)

theorem rate (late : 15≤k) (K q : ℕ) {d : ℕ → ℕ}
    (len : Rate (X:=X) (base k/2) (fun N _ => d N)) :
    Rate (X:=X) (3*base k/2) (fun N _ => work k K q N (d N)) := by
  have b := Opening.bill_rate (X:=X) late
  have lim : Rate (X:=X) 0 (fun N _ => limit k N) := ((Rate.c 10).left b).add (.c 1)
  have st : Rate (X:=X) 0 (fun N _ => setup k N (limit k N)) :=
    ((b.add (Opening.poly (BitYDispatch.small_setup k))).add ((Rate.c 24).left lim)).add (.c 150)
  have cap' := cap_rate (X:=X) late K q
  have sm := (((Rate.bits (X:=X)).add (.c 2)).pow (BitYSeed.exp sizeFast))
  have calls : Rate (X:=X) (base k/2) (fun N _ => budget k K q N (limit k N)) :=
    (((((Rate.c 4).left st).add sm).widen cap'.sign).add cap').add ((Rate.c 100).widen cap'.sign)
  have z : Rate (X:=X) 0 (fun N _ => size k N) :=
    ((Rate.c 4).left ((lim.add (.c k.size)).add .bits)).add (.c 5)
  have g : Rate (X:=X) (base k/2) (fun N _ => fuel k K q N (limit k N) (d N)) :=
    (((((calls.add ((Rate.c 24).left len)).add (st.widen len.sign)).add (sm.widen len.sign)).add
      ((bill_rate late).widen len.sign))).add ((Rate.c 150).widen len.sign)
  have v : Rate (X:=X) (base k/2) (fun N _ => volume k K q N (d N)) :=
    ((((Rate.c 40).left ((((Rate.c 4).left len).add (z.widen len.sign)).add
      ((Rate.c 2).widen len.sign))).add
        (((Rate.c 40).left ((z.add room_rate).add (.c 1))).widen len.sign)).add g).add
          ((Rate.c 40).widen len.sign)
  exact (TreeIO.cubic_rate producer v).widen (by linarith)

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.rate
