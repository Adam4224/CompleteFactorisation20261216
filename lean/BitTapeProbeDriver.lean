module

public import BitTapeProbeRecord
public import BitTapePreHitMainSetup

@[expose] public section

/-! The actual probe family and its exact residual suffix. No limit
on the suffix is assumed in the visit proof. -/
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
open BitDenseSeededWatchdog (exactForm)

theorem detected {α : Type} {R : Rel α} {z : BitProbePaidLoops.Run α} {v : T}
    (e : RRun R z v) : v.left=.nil ↔ z.1=none := by
  obtain ⟨a,b,rfl,h,_⟩ := e
  cases g : z.1 with
  | none =>
    rw [g] at h
    exact iff_of_true h rfl
  | some y =>
    rw [g] at h
    obtain ⟨_,rfl,_⟩ := h
    simp [T.left]

variable {n m : ℕ}

def family [NeZero N] (l : Main.Loaded k N n m) :=
  RoughProbeFamilyReader.run l.D.P test (correct l.rh l.grh)

theorem same [NeZero N] (l : Main.Loaded k N n m) :
    (family l).read l.tape=l.probes := by
  rw [family,RoughProbeFamilyReader.run_read]
  have hf := exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok
  exact (BitProbePaidCursor.family_value l.D.P l.forms hf l.table l.sound (correct l.rh l.grh)
    0 l.tape).symm

def Valid (k K q N : ℕ) :=
  ∀ [NeZero N] (r : Ready k N) (p : record k N) (u : List Bool),
    (reader r).read u=some (.row p,[]) →
    ∀ (l : Main.Loaded k N (mainIndex N) (auxiliaryIndex k N)), l.p=p →
      Observe.Parses (family l) program (header k N u) (budget k K q N u.length)

theorem valid (late : 15≤k) : ∃ K q : ℕ, ∀ᶠ N : ℕ in atTop, Valid k K q N := by
  obtain ⟨K,q,price⟩ := reached_visits late
  refine ⟨K,q,?_⟩
  filter_upwards [price] with N visit
  intro nz r p u e l eq w
  subst p
  obtain ⟨x,hx,f⟩ := replay r e w
  have hf := exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok
  obtain ⟨y,z,h,rel,_,le⟩ := visit _ _ l.dn l.dm l.D l.p l.ok.size hf (correct l.rh l.grh)
    w x (frame k N u w) hx
  have hn : Within input (frame k N u w) (num N) 5 := input_eval
  have h0 : Within (.literal .nil) (frame k N u w) (num 0) 1 := Within.literal
  have hw : Within (.snd .arg) (frame k N u w) (.bits w) 3 := Within.arg.right
  have g := BitYSetup.invoke hn (unary_count sizeFast hn) f h0 hw h
  refine ⟨y.left,g.fst.mono (by unfold budget;omega),?_⟩
  rw [detected rel,family,RoughProbeFamilyReader.run_read]
  exact iff_of_eq (congrArg (fun z => z=none)
    (BitProbePaidCursor.family_value l.D.P l.forms hf l.table l.sound (correct l.rh l.grh) 0 w))

end BitTape.Probe
#print axioms BitTape.Probe.valid
