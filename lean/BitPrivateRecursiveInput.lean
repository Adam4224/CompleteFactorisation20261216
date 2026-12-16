module

public import BitPrivateTopInput
public import ReachedInternalDescentDraft
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The actual private descent reuses a deterministic schedule and one
residue on each reached child. A carry changes level without reading bits. -/
namespace BitPrivateRecursiveInput

open FairStoppedSuffix FairStoppedSuffix.Reader
open SmallFactorStreamedTrials (Input ret transform)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedCounters (Calls)
open FifthIncomingNormalization (M)
open FifthIncoming (fieldPrimes offsets)
open LateInternalGeometry (lower upper cut)
open LateInternalRecursiveMachine (Key legal)
open NativeLateMainSchedule (levelBits width)
open BitScreenArithmeticGenusPrefix (Trial ExactTrial)
open LateInternalRecursiveMachine (keyAt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

structure Level where
  bits : ℕ
  frame : BitPrivateInternalInput.Params

structure Schedule where
  terminal : ℕ
  maxLabel : ℕ
  atLevel : ℕ → Level

noncomputable def reference (k N : ℕ) : Schedule :=
  ⟨lower k N, upper k N, fun j =>
    ⟨levelBits k N j, BitPrivateInternalInput.reference k N (levelBits k N j)⟩⟩

def legalTest (terminal maxLabel q : ℕ) : Bool :=
  NativeLiteralPrimeTest.test q && decide (2^terminal < q ∧ q ≤ 2^maxLabel)

theorem legal_test (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N q : ℕ) :
    legalTest (lower k N) (upper k N) q = true ↔ legal k N q := by
  simp only [legalTest, legal, Bool.and_eq_true, NativeLiteralPrimeTest.correct rh grh, decide_eq_true_iff]

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N Q r : ℕ) (S : Schedule) {n : ℕ} (F : FieldIncidences.Form (n+2)) (bad : ℤ) :
    (fuel j p : ℕ) → ZMod p → Input (Outcome N Word)
  | 0, _, _, _ => ret .failed
  | fuel+1, j, p, s =>
    let e := S.atLevel (j+1)
    if p ≤ 2^e.bits then
      if p ≤ 2^e.frame.cut then run rh grh genus N Q r S F bad fuel (j+1) p s
      else
        let child := fun q (t : ZMod q) w =>
          if legalTest S.terminal S.maxLabel q then run rh grh genus N Q r S F bad fuel (j+1) q t w
          else ret .failed w
        transform (BitPrivateInternalInput.live rh grh genus N p Q r s.val e.frame F bad child) Prod.snd
    else ret .failed

def launch (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (N Q r : ℕ) (S : Schedule) {n : ℕ} (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (fuel j q : ℕ) (s : ZMod q) : Input (Outcome N Word) :=
  if q ≤ 2^S.terminal then ret (.row [])
  else if legalTest S.terminal S.maxLabel q then run rh grh genus N Q r S F bad fuel j q s
  else ret .failed

def FieldReady (k N Q r : ℕ) : Prop :=
  Q ∈ fieldPrimes (M N) ∧ r ∈ offsets (M N) ∧ ∀ j,
    PhysicalStripFibres.low (M N) (width k N (levelBits k N j)) ≤
      PhysicalStripFibres.high (M N) (width k N (levelBits k N j))

theorem field_ready {k N Q r : ℕ} (hq : Q ∈ fieldPrimes (M N)) (hr : r ∈ offsets (M N))
    (big : 16 ≤ M N) : FieldReady k N Q r := by
  refine ⟨hq, hr, fun j => PhysicalStripRank.stripFits (big.trans ?_)⟩
  exact (Nat.mul_one (M N)).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_pos (by decide)))

theorem run_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (ready : FieldReady k N Q r) (fuel j : ℕ) (key : Key k N) :
    run rh grh genus N Q r (reference k N) F bad fuel j key.1.val key.2 =
      (ReachedInternalDescentDraft.run rh grh k N n Q r F bad fuel j key).read := by
  classical
  induction fuel generalizing j key with
  | zero => rfl
  | succ fuel ih =>
    let e := levelBits k N (j+1)
    by_cases room : key.1.val ≤ 2^e
    · by_cases carry : key.1.val ≤ 2^cut k N e
      · simpa only [run, ReachedInternalDescentDraft.run, reference,
          BitPrivateInternalInput.reference, ←show e = levelBits k N (j+1) from rfl,
          if_pos room, if_pos carry] using ih (j+1) key
      · let child (q : ℕ) (s : ZMod q) : Reader (Outcome N Word) :=
          if ok : legal k N q then ReachedInternalDescentDraft.run rh grh k N n Q r F bad fuel (j+1) (keyAt ok s)
          else .done .failed
        have childSame :
            (fun q (s : ZMod q) w =>
              if legalTest (lower k N) (upper k N) q then
                run rh grh genus N Q r (reference k N) F bad fuel (j+1) q s w else ret .failed w) =
            (fun q s => (child q s).read) := by
          funext q s w
          by_cases ok : legal k N q
          · simpa only [child, if_pos ((legal_test rh grh k N q).mpr ok), dif_pos ok] using!
              congrFun (ih (j+1) (keyAt ok s)) w
          · have no := fun yes => ok ((legal_test rh grh k N q).mp yes)
            simp only [child, if_neg no, dif_neg ok]; rfl
        have price := BitPrivateInternalInput.live_eq rh grh genus law k N e n key.1.val Q r key.2
          F bad child (NativeLateMainIncoming.incomingData key.1).1.pos ready.1 ready.2.1 (ready.2.2 _)
        simp only [run, ReachedInternalDescentDraft.run, reference,
          ←show e = levelBits k N (j+1) from rfl, if_pos room,
          show (BitPrivateInternalInput.reference k N e).cut = cut k N e from rfl, if_neg carry,
          SmallFactorStreamedTrials.read_bind, transform]
        erw [childSame,price]
        all_goals rfl
    · simp only [run, ReachedInternalDescentDraft.run, reference,
        ←show e = levelBits k N (j+1) from rfl, if_neg room]; rfl

theorem launch_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
    (law : ExactTrial genus) (k N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (ready : FieldReady k N Q r) (fuel j q : ℕ) (s : ZMod q) :
    launch rh grh genus N Q r (reference k N) F bad fuel j q s =
      (ReachedInternalDescentDraft.launch rh grh k N n Q r F bad fuel j q s).read := by
  unfold launch ReachedInternalDescentDraft.launch
  by_cases terminal : q ≤ 2^lower k N
  · erw [if_pos terminal, if_pos terminal]
    rfl
  · erw [if_neg terminal, if_neg terminal]
    by_cases ok : legal k N q
    · erw [if_pos ((legal_test rh grh k N q).mpr ok), dif_pos ok]
      exact run_eq rh grh genus law k N n Q r F bad ready fuel j (keyAt ok s)
    · have no := fun yes => ok ((legal_test rh grh k N q).mp yes)
      erw [if_neg no, dif_neg ok]
      rfl

end BitPrivateRecursiveInput

set_option linter.hashCommand false in
#print axioms BitPrivateRecursiveInput.launch_eq
