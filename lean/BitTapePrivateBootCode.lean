module

public import BitTapePrivateEndpoint
public import BitTapePrivateCaptureConfig
public import BitTapePrivateCaptureContract

@[expose] public section

/-! The three deterministic trees at the front of private capture. Read the
class request, export the shared leading coefficient and gcd, and initialize
the short controller packet only on a coprime result. -/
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

def ctx := Probe.Cache.packet l x u
def both := T.pair (Class.returned (some I)) (ctx l x u)
def cap := caps k N (columns k N (mainIndex N) (auxiliaryIndex k N) l.table)
def seed := packet N (.ofAccepted I) (cap l) (raw k N) 0 zeroCounts
def gcdOut := (PrivateChronological.guard N I.a).getD 0

def header := T.pair (.mk (.snd (.fst .arg)) (.literal (.bit true))) .nil
def exportBody :=
  let z := T.arg.fst
  let j := z.fst.fst
  let g := T.app (.literal Endpoint.guardCode) (.mk z.snd.fst.snd.snd j)
  T.mk j.fst g.fst.fst
def exportCode := T.pair exportBody .nil
def initBody :=
  let c := T.app (.literal Config.code) T.arg.snd
  let h := T.arg.snd.fst.snd.snd
  let q := T.mk h (.mk T.arg.fst.fst (.mk c.snd.fst (.mk c.fst (.literal (.pair (num 0) (counts zeroCounts))))))
  T.mk q (.literal (.bit false))
def init := T.pair initBody .nil

theorem header_ok : Call header (ctx l x u) (.pair (.pair (num k) (num N)) (.bit true)) 10 := by
  apply Call.body
  exact (Within.arg.left.right.mk Within.literal).mono (by decide)

theorem export_ok : Call exportCode (.pair (both l x u I) (num 0))
    (.pair (num I.a) (num (gcdOut I))) (BitYGuarded.allCost N+100) := by
  apply Call.body
  let p := T.pair (both l x u I) (num 0)
  have a : Within .arg (TreeIO.frame exportBody p .nil) p 2 := Within.arg
  have j := a.left.left.left
  have g := (Endpoint.guard_run I).run Within.literal (a.left.right.left.right.right.mk j)
  have eq : (Endpoint.guardResult I).left = num (gcdOut I) := by
    unfold Endpoint.guardResult gcdOut
    cases PrivateChronological.guard N I.a <;> rfl
  have val := g.left.fst
  rw [eq] at val
  exact (j.left.mk val).mono (by omega)

theorem init_ok {C : ℕ} (ready : Call Config.code (ctx l x u) (Config.value l) C) :
    Call init (both l x u I) (.pair (seed l I) (.bit false)) (2*C+100) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame initBody (both l x u I) .nil) (both l x u I) 2 := Within.arg
  have v := ready.run Within.literal a.right
  have q := a.right.left.right.right.mk
    (a.left.left.mk (v.right.left.mk (v.left.mk (Within.literal (y:=T.pair (num 0) (counts zeroCounts))))))
  exact (q.mk Within.literal).mono (by omega)

theorem gcd_spec : gcdOut I ≤ N ∧ (∀ d, PrivateChronological.guard N I.a=some d → 0<d) := by
  have pos := NeZero.pos N
  have a := Nat.le_of_dvd pos (Nat.gcd_dvd_right I.a N)
  have b := Nat.gcd_pos_of_pos_right I.a pos
  by_cases cop : I.a.gcd N=1 <;> simp [gcdOut,PrivateChronological.guard,cop,a,b]

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.export_ok
