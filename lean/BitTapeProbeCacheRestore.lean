module

public import BitTapeProbeCacheData

@[expose] public section

/-! Recover the accepted setup table in an arbitrary caller frame. -/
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

theorem restore [NeZero N] (r : Ready k N) {p : record k N}
    (e : (reader r).read u=some (.row p,[])) :
    ∃ x, Assembled (mainIndex N) (auxiliaryIndex k N) p x ∧
      ∀ q f : T, Within table (.pair (.pair (header k N u) q) f) (σ N (mainIndex N) (auxiliaryIndex k N) x)
        (setup k N u.length) := by
  obtain ⟨v,ev,h⟩ := Opening.receipt r u
  rw [e] at h
  obtain ⟨_,rfl,x,y,rfl,hx,_⟩ := h
  refine ⟨_,hx.2.1,?_⟩
  intro q f
  let ρ := T.pair (.pair (header k N u) q) f
  have a : Within seed ρ (head k N) 4 := Within.arg.left.right
  have n := BitYDispatch.takeTwo (unary_count fast_mainDegree a.right)
  have m := BitYDispatch.takeTwo (binary_count fast_auxiliaryDegree a.left a.right)
  rw [mainDegree_eq (NeZero.pos N)] at n
  rw [auxiliaryDegree_eq (NeZero.pos N)] at m
  have b : Within (.fst (.fst .arg)) ρ (.bits u.reverse) 4 := Within.arg.left.left
  have g := ScanReader.reverse u.reverse [] ρ
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have d := Within.app Within.lam (Within.mk b Within.literal) g
  have call := Within.app Within.literal (Within.mk a d) ev
  have rr := call.left.left.snd.fst
  refine (Within.mk a.right (Within.mk n (Within.mk m rr))).mono ?_
  unfold setup BitYDispatch.setup
  rw [mainDegree_eq (NeZero.pos N),auxiliaryDegree_eq (NeZero.pos N)]
  omega


def cost (k N : ℕ) :=
  BitYSetup.cost N (mainIndex N) (auxiliaryIndex k N) N.size (250*(N.size+1)^2)

def Valid (k N : ℕ) : Prop :=
  ∀ [NeZero N] (r : Ready k N) (l : Load k N) (u : List Bool),
    Main.setup r u=some (.row l.p,[]) →
      ∃ y, Assembled (mainIndex N) (auxiliaryIndex k N) l.p y ∧
        Installed l.p l.ok.size y (cost k N) (250*(N.size+1)^2) ∧
        ∀ q f : T, Within table (.pair (.pair (header k N u) q) f)
          (σ N (mainIndex N) (auxiliaryIndex k N) y) (setup k N u.length)

theorem valid (late : 15≤k) : ∀ᶠ N : ℕ in atTop, Valid k N := by
  obtain ⟨K,q,price⟩ := reached_visits late
  filter_upwards [price] with N visit
  intro nz r l u h
  obtain ⟨y,ass,run⟩ := restore r ((Opening.reads r u).trans h)
  have hf := exactForm l.S l.T l.large l.jp l.env l.pool l.widths l.p l.ok
  obtain ⟨_,_,_,_,ins,_⟩ := visit _ _ l.dn l.dm l.D l.p l.ok.size hf (correct l.rh l.grh)
    [] y .nil ass
  exact ⟨y,ass,ins,run⟩

def unpack := T.pair (.mk table (.snd .arg)) .nil
variable [NeZero N] (l : Load k N) (x : l.D.Probes)

theorem unpacked (v : Valid k N) (r : Ready k N)
    (h : Main.setup r u=some (.row l.p,[])) :
    ∃ y, Assembled (mainIndex N) (auxiliaryIndex k N) l.p y ∧
      Installed l.p l.ok.size y (cost k N) (250*(N.size+1)^2) ∧
      Call unpack (packet l x u) (.pair (σ N (mainIndex N) (auxiliaryIndex k N) y)
        (data l x)) (setup k N u.length+4) := by
  obtain ⟨y,ass,ins,run⟩ := v r l u h
  exact ⟨y,ass,ins,Call.body (((run (data l x) unpack).mk Within.arg.right).mono (by omega))⟩

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.unpacked
#print axioms BitTape.Probe.Cache.valid
