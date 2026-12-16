module

public import BitTapeProbeCachePaid
public import BitYFlagPhysical

@[expose] public section

/-! Recreate the resident family at the exact tariffs used by the row
encoder. Only the short packet needs to survive between calls. -/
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
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
open BitYProbeCount (RNumbers)
open BitYFlag (RFamily)
open BitYFamily (I Q)
open BitXCode (Arrow)


def flagBody := BitYFlag.formFamily (.fst (.snd (.fst (.fst .outer))))
  (.fst (.fst (.snd .arg))) (.fst (.snd (.fst (.snd .arg))))
  (.fst (.snd (.snd (.fst (.snd .arg))))) (.fst .arg) (.snd (.snd .arg))
  (.mk (.literal BitYSetup.metadata) (.fst (.snd .arg)))

def flagCode := T.pair (.app (.lam flagBody) (.app (.literal objectCode) .arg)) .nil
def flagTime (k N : ℕ) := allowance k N (limit k N)+200
def flagPrice (k N : ℕ) := BitYFlagPhysical.price k N (mainIndex N) (auxiliaryIndex k N)
def validPrice (k N : ℕ) := BitYFlagPhysical.validPrice N (mainIndex N) (auxiliaryIndex k N)

theorem flag_price {X : ℕ → Type} (late : 15≤k) : Rate (X:=X) 0 (fun N _ => flagPrice k N) := by
  obtain ⟨p,h⟩ := BitYFlagPhysical.limit_small k
  have z : Rate (X:=X) 0 (fun N _ => BitYFlagPhysical.limit k N) :=
    ((Rate.bits.add (Rate.c 2)).pow p).mono (Eventually.of_forall fun _ _=>h _)
  exact (z.add (price late)).add (.c 15)

theorem flag_time {X : ℕ → Type} (late : 15≤k) : Rate (X:=X) 0 (fun N _ => flagTime k N) :=
  (allowance_rate late).add (.c 200)

theorem valid_price {X : ℕ → Type} (late : 15≤k) : Rate (X:=X) 0 (fun N _ => validPrice k N) :=
  ((price late).add ((Rate.bits.pow 3).add (.c 1))).add (Rate.bits.pow 8)

variable [NeZero N] (l : Load k N) (x : l.D.Probes)

def F := BitPublicResidentField.family l.D x l.table l.sound
def context (l : Load k N) (x : l.D.Probes) (y g : T) :=
  T.pair g (.pair (entry l y) (data l x))
def familyTree (l : Load k N) (x : l.D.Probes) (y g : T) :=
  BitYFlag.bundle (mainIndex N) (auxiliaryIndex k N) g (data l x) (metaFn (entry l y))

theorem resident {y : T} (ins : Installed l.p l.ok.size y (cost k N) (250*(N.size+1)^2)) :
    Lookups (fun _=>RNumbers) (cost k N) l.table (metaFn (entry l y)) := by
  intro i
  obtain ⟨_,_,z,_,_,_,c,r,_⟩ := ins i
  exact ⟨z,c,r⟩

theorem formed (u : List Bool) (y g : T) (p : T) :
    Within flagBody (.pair (context l x y g) (.pair flagBody (.pair (packet l x u) p)))
      (familyTree l x y g) 190 := by
  let ρ := T.pair (context l x y g) (.pair flagBody (.pair (packet l x u) p))
  have a : Within .arg ρ (.pair g (.pair (entry l y) (data l x))) 2 := Within.arg
  have h : Within .outer ρ (.pair (packet l x u) p) 3 := Within.outer
  have j : Within (.fst (.snd (.fst (.fst .outer)))) ρ (num k) 7 :=
    h.left.left.right.left
  have t := a.right.left
  exact (BitYFlag.family_counted j t.left t.right.left t.right.right.left
    a.left a.right.right (Within.mk Within.literal t)).mono (by omega)

def Prepared (l : Load k N) (x : l.D.Probes) (u : List Bool) :=
    ∃ y g, Assembled (mainIndex N) (auxiliaryIndex k N) l.p y ∧
      Installed l.p l.ok.size y (cost k N) (250*(N.size+1)^2) ∧ Object l g ∧
      Call objectCode (packet l x u) (context l x y g) (allowance k N (limit k N)) ∧
      BitYFlagMark.Valid l.table (metaFn (entry l y)) (validPrice k N) ∧
      Call flagCode (packet l x u) (familyTree l x y g) (flagTime k N) ∧
      RFamily N N.size (F l x) (familyTree l x y g) ∧
      BitYFlag.Ready (F l x) (familyTree l x y g) (flagPrice k N)

omit [NeZero N] in
theorem flagged (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (r : Ready k N) (l : Load k N) (u : List Bool),
      u.length ≤ limit k N → Main.setup r u=some (.row l.p,[]) →
      l.S=mainSeed r → l.T=auxiliarySeed r → ∀ x, Prepared l x u := by
  filter_upwards [valid late, BitYFlagPhysical.enough late, BitYFlagPhysical.valid late]
    with N ok ready enough
  intro nz r l u len e hs ht x
  obtain ⟨y,g,ass,ins,obj,ev⟩ := object l x ok r hs ht e
  obtain ⟨fit,le,time⟩ := ready _ _ l.dn l.dm l.D
  have v := resident l ins
  have pr := fast l x
  have probes : Arrow (I N.size) (Q l.D.P) x (data l x) := by
    intro i z hz
    obtain ⟨y,a,h⟩ := pr.value i z hz
    exact ⟨y,a,h.value⟩
  have call := ev.mono (show allowance k N u.length ≤ allowance k N (limit k N) by
    unfold allowance setup;omega)
  refine ⟨y,g,ass,ins,obj,call,enough _ _ l.dn l.dm l.D _ l.sound v,?_,
    BitYFlag.bundle_exact l.sound obj.1 probes v.value,
    BitYFlag.ready_bundle obj.1 obj.2.1 obj.2.2.1 obj.2.2.2 l.sound pr v fit le time⟩
  exact Call.body ((Within.app Within.lam (call.run Within.literal Within.arg)
    (formed l x u y g flagCode)).mono (by unfold flagTime;omega))

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.flagged
#print axioms BitTape.Probe.Cache.flag_price
