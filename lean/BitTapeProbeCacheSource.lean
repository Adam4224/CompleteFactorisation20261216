module

public import BitTapeProbeCacheRestore
public import BitYResumeSource

@[expose] public section

/-! A short re-entry procedure into the exact source frame used by
the charged private driver and its auxiliary counterpart. -/
noncomputable section
namespace BitTape.Probe.Cache
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYProbeCount (access)
open BitYFamily (slot Lookups)
open NativeMixedLedger (FieldSlot)
open TreeIO (width)
set_option maxHeartbeats 8500000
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

open BitYSeedBuild (closure primary secondary)
open BitYBaseCalls (c e Coefficients)
open BitYSetup (RSeed)
open BitYFlag (RData AuxCalls)
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
open BitXCode (Realizes RN erased)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)

def objEnv := (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.snd (.snd (.snd table))) (T.mk (.literal .nil)
    (T.mk (closure (secondary c e) idx input) (T.mk (.literal .nil)
    (T.mk (closure (primary c e) idx input) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.fst (.snd (.snd table))) (T.mk (.literal .nil)
    (T.mk (.fst (.snd table)) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk (.literal .nil) (T.mk (.literal .nil)
    (T.mk input (T.mk (.literal .nil)
    (T.mk idx (T.mk (.literal .nil)
    (.literal .nil)))))))))))))))))))))))))))))))))
def layout (k N : ℕ) (y X Y : T) := (T.pair .nil (T.pair .nil
    (T.pair y (T.pair .nil
    (T.pair Y (T.pair .nil
    (T.pair X (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair (num (auxiliaryIndex k N)) (T.pair .nil
    (T.pair (num (mainIndex N)) (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair .nil (T.pair .nil
    (T.pair (num N) (T.pair .nil
    (T.pair (num k) (T.pair .nil
    .nil))))))))))))))))))))))))))))))))
def objBody := T.mk (.app (.mk (.literal BitYResume.src) objEnv) (.literal .nil))
    (.mk table (.snd .arg))
def objectCode := T.pair objBody .nil
def allowance (k N b : ℕ) := 5*setup k N b+BitYSeedBuild.total k N+4000

variable [NeZero N] (l : Load k N) (x : l.D.Probes)

def Object (g : T) := RData k N (mainIndex N) (auxiliaryIndex k N) l.D g ∧
    Coefficients N (mainIndex N) g.left ∧ Coefficients N (auxiliaryIndex k N) g.right.left ∧
    AuxCalls l.D g (access N.size+500)

theorem source
    {y X Y : T} (h : Assembled (mainIndex N) (auxiliaryIndex k N) l.p y)
    (sx : RSeed N (mainIndex N) (M N) l.S X)
    (sy : RSeed N (auxiliaryIndex k N) (fieldHeight k N) l.T Y)
    (cx : Coefficients N (mainIndex N) X) (cy : Coefficients N (auxiliaryIndex k N) Y) :
    ∃ g, Within BitYResume.src (.pair .nil (.pair BitYResume.src (layout k N y X Y))) g 3000 ∧
      Object l g := by
  let ρ := T.pair .nil (.pair BitYResume.src (layout k N y X Y))
  have ev := within_eval% BitYResume.src at ρ using []
  have rows := (BitYSetup.assembled (b:=mainIndex N+auxiliaryIndex k N) (by omega) (by omega) h).1
  exact ⟨_,ev.mono (by decide),BitYResume.object (ρ:=ρ) l.widths l.ok rfl rfl rfl rfl
    rfl rfl rfl sx sy cx cy rows ev.value⟩

theorem object (v : Valid k N) (r : Ready k N) (hs : l.S=mainSeed r) (ht : l.T=auxiliarySeed r)
    (h : Main.setup r u=some (.row l.p,[])) :
    ∃ y g, Assembled (mainIndex N) (auxiliaryIndex k N) l.p y ∧
      Installed l.p l.ok.size y (cost k N) (250*(N.size+1)^2) ∧ Object l g ∧
      Call objectCode (packet l x u)
        (.pair g (.pair (σ N (mainIndex N) (auxiliaryIndex k N) y) (data l x)))
        (allowance k N u.length) := by
  obtain ⟨y,ass,ins,run⟩ := v r l u h
  let ρ := T.pair (packet l x u) objectCode
  have hk : Within idx ρ (num k) 5 := Within.arg.left.right.left
  have hn : Within input ρ (num N) 5 := Within.arg.left.right.right
  have ak : Realizes RN k idx ρ := ⟨_,hk.value,rfl⟩
  have an : Realizes RN N input ρ := ⟨_,hn.value,rfl⟩
  obtain ⟨X,hX⟩ := BitYSeedBuild.primary_count c e hk hn
  obtain ⟨Y,hY⟩ := BitYSeedBuild.secondary_count c e hk hn
  have cx := BitYBaseCalls.left hk hn hX.value
  have cy := BitYBaseCalls.right hk hn hY.value
  rw [mainDegree_eq (NeZero.pos N)] at cx
  rw [auxiliaryDegree_eq (NeZero.pos N)] at cy
  obtain ⟨_,ax,sx⟩ := (((YPrograms.correct.BitOrderedBaseSeed.mainSeed ρ).app ak).app an).app (erased r ρ)
  obtain ⟨_,ay,sy⟩ := (((YPrograms.correct.BitOrderedBaseSeed.auxiliarySeed ρ).app ak).app an).app (erased r ρ)
  rw [BitYProbeCount.evaluation_unique ax hX.value,←hs] at sx
  rw [BitYProbeCount.evaluation_unique ay hY.value,←ht] at sy
  obtain ⟨g,ev,obj⟩ := source l ass sx sy cx cy
  have tab := run (data l x) objectCode
  have prep := (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk tab.right.right.right (Within.mk (Within.literal (y:=.nil))
    (Within.mk hY (Within.mk (Within.literal (y:=.nil))
    (Within.mk hX (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk tab.right.right.left (Within.mk (Within.literal (y:=.nil))
    (Within.mk tab.right.left (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk (Within.literal (y:=.nil)) (Within.mk (Within.literal (y:=.nil))
    (Within.mk hn (Within.mk (Within.literal (y:=.nil))
    (Within.mk hk (Within.mk (Within.literal (y:=.nil))
    (Within.literal (y:=.nil))))))))))))))))))))))))))))))))))
  have loaded := Within.app (Within.mk Within.literal prep) Within.literal ev
  refine ⟨y,g,ass,ins,obj,Call.body ((loaded.mk (tab.mk Within.arg.right)).mono ?_)⟩
  unfold allowance BitYSeedBuild.total
  omega

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.object
