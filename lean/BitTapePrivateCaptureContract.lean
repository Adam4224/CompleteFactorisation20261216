module

public import BitTapePrivateCaptureData
public import BitTapeProbeCacheFlag
public import BitTapePreHitMainStage

@[expose] public section

/-! The private capture boundary used by the cache-to-public bridge.
On the row arm all books are in chronological order. A direct arm keeps
only its bounded local books and a verified factor output. -/
noncomputable section
namespace BitTape.Private.Capture
open BitXCode (T num)
open TreeIO (width tape)
open BitTape.Compact (bin)
open BitTape.PreHit.Main (Stage)
open BitTape.PreHit
open BitTape.Probe
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
open BitPublicAttempt (Ready)
open ReachedVerifiedFactorOutput (Factor)
open FifthIncomingNormalization (M)
open Filter
set_option maxRecDepth 32000
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 100000

def entry (ctx : T) : Store Port Cell := bank ctx [] [] [] [] [] [] [] [] Books.blank

def rows {k N : ℕ} [NeZero N] {s : Stage k N} (ctx : T) (p : s.Panel) : Store Port Cell :=
  bank ctx (bin p.start) [] [] [] [] [] [] [.bit true]
    ⟨Log.obs p.obs,Log.kept p.kept,Log.scalars p.scalars⟩

def Direct {N : ℕ} (P : Draw.Block Port) (ctx : T) (d : Factor N) (w t : List Bool) (L K : ℕ) : Prop :=
  ∃ (u : List Bool) (shared : ℕ) (logs : Books), w=u++t ∧ shared.size≤N.size+3 ∧ logs.cells≤L ∧
    P.Exec (entry ctx) (bank ctx (bin shared) (bin d.val) [] [] [] [] [] [.bit false] logs) u K

def Panel {k N : ℕ} [NeZero N] {s : Stage k N} (P : Draw.Block Port) (ctx : T) (p : s.Panel)
    (w : List Bool) (W L K : ℕ) : Prop :=
  ∃ u, w=u++p.middle ∧ P.Exec (entry ctx) (rows ctx p) u K ∧ p.start.size≤N.size+3 ∧
    (Log.obs p.obs).length+(Log.kept p.kept).length+(Log.scalars p.scalars).length≤L ∧
    (∀ r∈p.kept,width (.pair (num r.1) (Log.recordsTree r.2))≤W) ∧
    (∀ r∈p.scalars,width (.pair (num r.1) (BitYPrivate.rowTree r.2))≤W) ∧
    p.kept.length≤BitPrivateInitializedSlot.raw k N

def Spec (P : Draw.Block Port) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (k : ℕ) (β : ℝ) (W L K : ℕ→ℕ) :=
  Rate (X:=fun _=>Unit) 0 (fun N _=>W N) ∧
  Rate (X:=fun _=>Unit) (2*base k) (fun N _=>L N) ∧
  Rate (X:=fun _=>Unit) β (fun N _=>K N) ∧
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ, ∀ (u w : List Bool), D≤w.length → u.length≤BitTape.Opening.limit k N →
      ∀ (r : Ready k N) (l : Cache.Load k N), Main.setup r u=some (.row l.p,[]) →
        l.S=mainSeed r → l.T=auxiliarySeed r →
        ∀ (x : l.D.Probes), Cache.Prepared l x u →
          let s := l.stage x w
          let ctx := Cache.packet l x u
          (∀ d t, s.Guard d t ∨ s.Screen d t → Direct P ctx d w t (L N) (K N)) ∧
          (∀ p : s.Panel, Panel P ctx p w (W N) (L N) (K N))

end BitTape.Private.Capture
