module

public import BitTapePrivateBootRate
public import BitTapePrivateBootLogs
public import BitTapePrivateBootPolicy
public import BitTapePrivateChronologyTail

@[expose] public section

/-! Cover every private route on every prepared packet once the
slot block is available. The rate proof separates short bootstrap work,
the joined reserve and the one-time linear rewind. -/
noncomputable section
namespace BitTape.Private.Capture.Boot
open BitXCode (T num)
open BitYCost (Call Within)
open TreeIO (state width tape)
open BitTape.Compact (bin)
open KalaiClassLaw (Reduced)
open BitTape.Probe.Cache (Load)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitPrivateInitializedSlot (raw caps columns)
open MainPrivateScreenScan (zeroCounts)
open PrivateCanonicalProduct (PairCode)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 120000
set_option autoImplicit false
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)

open Filter
open BitYBackend (Rate)
open BitTape.Probe.Cache (Prepared)
open PrintedScheduleCoefficient (pivot)
open FifthIncomingNormalization (M)
open BitTape.Private.Chronology (bound total gain)
variable {R : Draw.Block Port} {P : Draw.Block Pair.Port} {W F : ℕ→ℕ} {d : ℕ}

def Policy (R : Draw.Block Port) (P : Draw.Block Pair.Port) (k d : ℕ) (W F : ℕ→ℕ) : Prop :=
  Rate (X:=fun _=>Unit) 0 (fun N _=>F N) ∧
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
    16≤M N → ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool),
      u.length ≤ Opening.limit k N → Prepared l x u →
      Entry.Served P (ctx l x u) N (W N) (BitYSparse.privateTrial l.D l.rh l.grh l.table) →
      All l x u R d (gain k N (W N)) (F N)

theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (late : 15≤k)
    (service : Entry.Spec P k W) (policy : Policy R P k d W F) :
    ∃ U L J, Spec (block R) rh grh k (pivot k) U L J := by
  obtain ⟨wr,served⟩ := service
  obtain ⟨fr,laps⟩ := policy
  obtain ⟨C,cr,config⟩ := Config.config_ready late
  obtain ⟨K,kr,price⟩ := cost_bound late d fr
  have b := Chronology.bound_rate late wr
  have lrate := Chronology.total_rate late wr
  have a := rate late cr
  let U := fun N=>bound k N (W N)
  let L := fun N=>total k N (W N)
  let J := fun N=>cost (allowance k N (C N)+K N) (L N)
  have c := Rate.c (X:=fun _=>Unit)
  have r := (((a.widen kr.sign).add kr).add ((c 1).widen kr.sign)).add
    ((((c 5).left lrate).widen (raw_rate_le late)).add ((c 29).widen kr.sign))
  refine ⟨U,L,J,b,lrate,r,?_⟩
  filter_upwards [served,laps,config,price,Probe.fields_small late] with N svc runSlot ready bill geo
  intro test good big nz
  obtain ⟨D,tail⟩ := Chronology.tail k N
  refine ⟨D,?_⟩
  intro u w long short r l setup hs ht x prepared
  have serve := svc test good big l x u short prepared
  have bound := runSlot test good big l x u short prepared serve
  have pay := charge big bound (bill (cols l))
  obtain ⟨ok,size⟩ := ready l x u prepared
  have small := fun I=>debit_le l x u I geo short size
  have trace := run good.2.1 ok small pay (tail l x w long serve)
  exact ⟨fun _ _ hit=>direct serve trace hit,panel serve trace⟩

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.complete
