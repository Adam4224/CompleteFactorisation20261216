module

public import BitTapeProbeDriver
public import BitYFlagProbed

@[expose] public section

/-! Recover both levels of bounded lookup for the actual accepted
prefix. Only the observed bits are used to recreate the closures. -/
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

open BitDenseSeededWatchdog (exactForm)

theorem accepted {α : Type} {R : Rel α} {z : BitProbePaidLoops.Run α} {y : T}
    {x : α} (e : RRun R z y) (hit : z.1=some (some x,[])) :
    ∃ a b, y=BitYSetup.accepted a b z.2 := by
  obtain ⟨a,b,rfl,h,rfl⟩ := e
  rw [hit] at h
  obtain ⟨_,rfl,_,_,rfl,⟨_,rfl,_⟩,_⟩ := h
  exact ⟨_,_,rfl⟩

def atSlots := T.fst (.fst (.fst program))

def Access (k K q N : ℕ) :=
  ∀ [NeZero N] (r : Ready k N) (u w : List Bool)
    (l : Main.Loaded k N (mainIndex N) (auxiliaryIndex k N)),
    (reader r).read u=some (.row l.p,[]) → ∀ x, (family l).read w=some (some x,[]) →
    ∃ a, Within atSlots (frame k N u w) a (budget k K q N u.length+3) ∧
      Lookups (PricedProbe l.D.P) (access N.size+15) x a

theorem access_ok (late : 15≤k) : ∃ K q : ℕ, ∀ᶠ N : ℕ in atTop, Access k K q N := by
  obtain ⟨K,q,price⟩ := reached_visits late
  refine ⟨K,q,?_⟩
  filter_upwards [price] with N visit
  intro nz r u w l e out read
  obtain ⟨x,hx,f⟩ := replay r e w
  have hf := exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok
  obtain ⟨y,z,h,rel,tab,le⟩ := visit _ _ l.dn l.dm l.D l.p l.ok.size hf (correct l.rh l.grh)
    w x (frame k N u w) hx
  have hn : Within input (frame k N u w) (num N) 5 := input_eval
  have h0 : Within (.literal .nil) (frame k N u w) (num 0) 1 := Within.literal
  have hw : Within (.snd .arg) (frame k N u w) (.bits w) 3 := Within.arg.right
  have g := BitYSetup.invoke hn (unary_count sizeFast hn) f h0 hw h
  rw [family,RoughProbeFamilyReader.run_read] at read
  have hit : (BitYSetup.probed (D:=l.D) l.ok.size hf (correct l.rh l.grh) 0 w).1 =
      some (some out,[]) :=
    (BitProbePaidCursor.family_value l.D.P l.forms hf l.table l.sound (correct l.rh l.grh) 0 w).trans read
  obtain ⟨a,b,rfl⟩ := accepted rel hit
  have pr := BitYFlag.probed_access tab hit h.value
  exact ⟨a,g.left.left.left.left.mono (by unfold budget;omega),pr⟩

end BitTape.Probe
#print axioms BitTape.Probe.access_ok
