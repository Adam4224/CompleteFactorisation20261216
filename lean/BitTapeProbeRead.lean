module

public import BitTapeProbeQuery

@[expose] public section

/-! Physical access to stored observations, uniformly over all
successful histories at one schedule. -/
noncomputable section
namespace BitTape.Probe
open BitXCode (T num)
open BitYCost (Within Call)
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYBackend (Rate)
open BitYSetup (σ Assembled sizeFast)
open BitTape.Opening (head parser bill reader record)
open NativeLiteralPrimeTest (test correct)
open FairStoppedSuffix (Reader)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 32000
variable {k N K q : ℕ} {u w t : List Bool}
open BitTape.PreHit
open BitXCode (RRun Rel)
open BitYFamily (Lookups slot)
open BitYFlag (PricedProbe)
open BitYProbeCount (access)
open NativeMixedLedger (FieldSlot)
open NativeProbeIdealField (count)

open Opening (limit)
open BitZPrice (index)
open BitYCutoff (f)

def ReadyQueries (k N : ℕ) (s : ℕ) :=
  ∀ [NeZero N] (r : Ready k N) (l : Main.Loaded k N (mainIndex N) (auxiliaryIndex k N))
    (u : List Bool), u.length≤limit k N → Main.setup r u=some (.row l.p,[]) →
    ∀ x t, l.probes=some (some x,t) →
    ∃ v, l.tape=v++t ∧ (family l).read v=some (some x,[]) ∧
      ∀ (i : FieldSlot N.size) (j : Fin (count (l.D.P i))),
        (TreeIO.body accessor).Exec (TreeIO.state (request (N:=N) (header k N u) v i j.val) true)
          (TreeIO.state (digits (x i j)) false) s

theorem length_rate {X : ℕ → Type} (late : 15≤k) (K q : ℕ) :
    Rate (X:=X) (base k/2) (fun N _ => bound k K q N) := by
  have b := Opening.bill_rate (X:=X) late
  have lim : Rate (X:=X) 0 (fun N _ => limit k N) := ((Rate.c 10).left b).add (.c 1)
  have st : Rate (X:=X) 0 (fun N _ => setup k N (limit k N)) :=
    ((b.add (Opening.poly (BitYDispatch.small_setup k))).add ((Rate.c 24).left lim)).add (.c 150)
  have cap' := cap_rate (X:=X) late K q
  have sm := (((Rate.bits (X:=X)).add (.c 2)).pow (BitYSeed.exp sizeFast))
  have calls : Rate (X:=X) (base k/2) (fun N _ => budget k K q N (limit k N)) :=
    (((((Rate.c 4).left st).add sm).widen cap'.sign).add cap').add ((Rate.c 100).widen cap'.sign)
  exact ((Rate.c 10).left calls).add ((Rate.c 1).widen cap'.sign)

theorem queries (late : 15≤k) :
    ∃ s : ℕ → ℕ, Rate (X:=fun _ => Unit) (3*base k/2) (fun N _ => s N) ∧
      ∀ᶠ N : ℕ in atTop, ReadyQueries k N (s N) := by
  obtain ⟨K,q,h⟩ := valid late
  obtain ⟨V,m,g⟩ := access_ok late
  let cost := fun N => queryCost k V m N (bound k K q N)
  refine ⟨cost,cost_rate late V m (d:=bound k K q) (length_rate late K q),?_⟩
  filter_upwards [h,g,fields_small late] with N ok ready geo
  intro nz r l u len e x t hit
  obtain ⟨v,eq,short,seen,_⟩ := received ok r e l rfl len hit
  exact ⟨v,eq,seen,fun i j => query r l ready geo ((Opening.reads r u).trans e)
    seen i j (bound k K q N) len short⟩

end BitTape.Probe
#print axioms BitTape.Probe.queries
