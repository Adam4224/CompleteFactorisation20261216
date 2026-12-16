module

public import BitTapeProbeAccess

@[expose] public section

/-! Read the prime and root at a requested position in a successful
single-field transcript. The evaluator projects the two integers before
any tree is serialized, so the captured environments stay private. -/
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

open NativeProbeIdealField (Population)
open BitXCode (residue)
open TreeIO (width)
open NativeInitializedField (Proposal)

def request (h : T) (w : List Bool) (i : FieldSlot N.size) (j : ℕ) :=
  T.pair (.pair (slot i) (num j)) (ScanReader.buffer h w)
def extract := T.mk (.mk (.fst .arg) (.fst (.snd (.snd .arg)))) (.literal (.bit false))
def loadCode := T.app (.literal (.pair program .nil)) (.mk (.snd (.snd .arg))
    (.app (.lam ScanReader.reverseCode) (.mk (.fst (.snd .arg)) (.literal .nil))))
def entryCode := T.app (.lam extract) (.app
    (.app (.fst (.fst (.fst loadCode))) (.fst (.fst .arg))) (.snd (.fst .arg)))
def accessor := T.pair entryCode .nil
def digits {n w : ℕ} {P : Proposal N n} (y : Population P w) :=
  T.pair (num y.val.p) (residue y.val.p y.val.r)
def charge (b m c d : ℕ) := b+24*m+access c+access d+160

theorem extract_run {n w : ℕ} {P : Proposal N n} {y : Population P w} {t : T}
    (h : BitYProbeCount.RPopulation P w y t) (ρ : T) :
    Within extract (.pair t (.pair extract ρ)) (.pair (digits y) (.bit false)) 11 := by
  have a : Within .arg (.pair t (.pair extract ρ)) t 2 := Within.arg
  have p : t.left=num y.val.p := h.1
  have q : t.right.right.left=residue y.val.p y.val.r := h.2.2.1
  rw [digits,←p,←q]
  exact (a.fst.mk a.snd.snd.fst).mk Within.literal

theorem lookup [NeZero N] (r : Ready k N) (l : Main.Loaded k N (mainIndex N) (auxiliaryIndex k N))
    (valid : Access k K q N) (e : (reader r).read u=some (.row l.p,[]))
    {x : l.D.Probes} (seen : (family l).read w=some (some x,[]))
    (i : FieldSlot N.size) (j : Fin (count (l.D.P i))) :
    Call accessor (request (N:=N) (header k N u) w i j.val)
      (.pair (digits (x i j)) (.bit false))
      (charge (budget k K q N u.length) w.length N.size (count (l.D.P i))) := by
  obtain ⟨v,ev,h⟩ := valid r u w l e x seen
  obtain ⟨t,f,g⟩ := h i
  obtain ⟨z,c,a⟩ := g j
  let ρ := T.pair (request (N:=N) (header k N u) w i j.val) accessor
  have d : Within .arg ρ (request (N:=N) (header k N u) w i j.val) 2 := Within.arg
  have b := ScanReader.reverse w.reverse [] ρ
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  have rv := Within.app Within.lam (Within.mk d.right.left Within.literal) b
  have slot_run : Within (.fst (.fst (.fst loadCode))) ρ v
      (budget k K q N u.length+24*w.length+70) := by
    unfold atSlots at ev
    obtain ⟨m',lim,run⟩ := ev
    cases run with
    | fst e₁ =>
      cases e₁ with
      | fst e₂ =>
        cases e₂ with
        | fst e₃ =>
          have z := Within.app Within.literal (Within.mk d.right.right rv) (BitYCost.exact_cost e₃)
          exact z.fst.fst.fst.mono (by omega)
  have use := c.run (f.run slot_run d.left.left) d.left.right
  exact ⟨_,_,rfl,(Within.app Within.lam use (extract_run a ρ)).mono (by unfold charge;omega)⟩

end BitTape.Probe
#print axioms BitTape.Probe.lookup
