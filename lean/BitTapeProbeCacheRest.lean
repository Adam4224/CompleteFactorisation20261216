module

public import BitTapeProbeCachePaid
public import BitTapeProbeDone

@[expose] public section

/-! Eliminate physical setup and probes, including materialization of
the resident data. Future runs start at the small serialized packet. -/
noncomputable section
namespace BitTape.Probe.Cache
open BitTape.Compact (Stack bin)
open BitTape.PreHit.Main
open BitTape.PreHit.Main.Front (Wide Mem)
open BitTape.PreHit
open BitPublicAttempt (Ready)
open BitXHeap (Safe)
open BitYBackend (Final Rate Cost)
open ReachedVerifiedFactorOutput (Factor)
open FifthIncomingNormalization (M)
open BitYDispatch (ceiling)
open LateAuxiliarySchedule (base)
open Filter
open Opening.Post (mount)
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
set_option maxHeartbeats 4800000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
variable {k N n : ℕ} {u w t v : List Bool}

def loaded [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) :=
  Front.bank (output k N (packet l x u)) (fun _ => [])
def prep := Opening.Post.mount.drawSub block.draw

variable (B : Draw.Block Wide)
def Direct (m : Mem) (N : ℕ) (t : List Bool) (n : ℕ) : Prop :=
  ∃ (a : Mem) (xs : List Bool) (d : ℕ), B.Exec m a xs n ∧ xs <+: t ∧ Safe N d ∧
    a (.inl .x)=bin N ∧ a (.inl .d)=bin d

def Enter (m : Mem) (k N : ℕ) (t : List Bool) (n : ℕ) (params : Final k N → List Cell) [NeZero N] : Prop :=
  ∃ (z : Final k N) (c : Store Stack Cell) (xs tail : List Bool) (d : Factor N),
    B.Exec m (Front.bank c (Joined.initial z)) xs n ∧ c .d=[] ∧
    c .clock=params z ∧ xs++z.call.tail <+: t ∧ (z.scalars.map Prod.fst).Pairwise (·<·) ∧
    Stage.Paid z.call z.call.mark tail ∧ Stage.Completed z d

def Capture (k : ℕ) (s : ℕ → ℕ) (params : Bundle.Data k) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ, ∀ u t : List Bool, D≤t.length → u.length≤Opening.limit k N →
      ∀ (r : Ready k N) (l : Load k N), Main.setup r u=some (.row l.p,[]) →
        l.S=mainSeed r → l.T=auxiliarySeed r →
        ∀ x d tail, (l.stage x t).Win d tail →
          Direct B (loaded l x u) N t (s N) ∨ Enter B (loaded l x u) k N t (s N) (params N)

def cachedBlock := prep.seq B
variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

theorem capture {s : ℕ → ℕ} {a : ℝ} {params : Bundle.Data k}
    (late : 15≤k) (le : 2*base k≤a)
    (rate : Rate (X:=fun _ => Unit) a (fun N _ => s N)) (h : Capture B k s params) :
    ∃ p : ℕ → ℕ, Rate (X:=fun _ => Unit) a (fun N _ => p N) ∧
      Rest.Capture (cachedBlock B) rh grh k p params := by
  obtain ⟨b,paid,ok⟩ := complete late
  have z := paid.widen (show 3*base k/2 ≤ a by linarith only [paid.sign,le])
  refine ⟨fun N => b N+1+s N,(z.add ((Rate.c 1).widen rate.sign)).add rate,?_⟩
  filter_upwards [ok,h] with N ready go
  intro test good big nz
  obtain ⟨D,next⟩ := go test good big
  refine ⟨D,?_⟩
  intro u v t len sm r p hit e l x seen _ d tail win
  have run : prep.Exec (Rest.observed k N u v) (loaded l x u) [] (b N) :=
    Opening.Post.mount.drawRun (ready r l u v sm hit x seen).draw (fun _ => rfl) (fun _ => rfl)
      (by rintro (i|i) h;cases h;rfl)
  rcases next u t len sm r l hit rfl rfl x d tail win with a|a
  · obtain ⟨y,w,d,f,q⟩ := a
    exact Or.inl ⟨y,w,d,run.seq f,q⟩
  · obtain ⟨z,c,w,t,d,f,q⟩ := a
    exact Or.inr ⟨z,c,w,t,d,run.seq f,q⟩

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.capture
