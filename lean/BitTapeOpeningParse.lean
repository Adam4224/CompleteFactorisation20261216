module

public import BitTapeOpeningReader
public import BitTapeGenusWord

@[expose] public section

/-! Keep the observed prefix in reverse order between queries. The
setup parser runs against the chronological order. A factor terminal
emits a proper divisor, a row or failed draw emits an empty result. -/
noncomputable section
namespace BitTape.Opening
open BitXCode BitYCost
open BitYSeedBuild (primary secondary closure)
open BitYBaseCalls (c e)
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYArithmetic (primeCode)
open BitYSetup (RSeed)
open NativeLiteralPrimeTest (test)
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
open MainInternalChildLoop (Outcome)
open FairStoppedSuffix (Reader)
open RoughFieldProbeComposition (Records)
set_option maxHeartbeats 7000000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 20000
variable {k N : ℕ} {w t : List Bool}

open BitYPre (reportedTree)
open SmallFactorBranch (Divisor)
open TreeIO (frame)

def reverseCode : T :=
  .branch (.fst .arg) (.snd .arg)
    (.app .self (.mk (.snd (.fst .arg)) (.mk (.fst (.fst .arg)) (.snd .arg))))

theorem reverse (a b : List Bool) (ρ : T) :
    Within reverseCode (frame reverseCode (.pair (.bits a) (.bits b)) ρ)
      (.bits (a.reverse++b)) ((a.length+1)*24) := by
  induction a generalizing b with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by simp)
  | cons d a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (Within.arg.left.yes (Within.self.app
      (Within.arg.left.right.mk (Within.arg.left.left.mk Within.arg.right)) (ih (d::b)))).mono
      (by omega)

def buffer (k N : ℕ) (w : List Bool) := T.pair (.bits w.reverse) (head k N)
def decideBody : T :=
  let ans := T.fst (.fst .arg)
  let tag := T.fst ans
  let miss := T.literal (.pair .nil (.bit false))
  let hit := T.mk (.mk (.fst (.snd ans)) (.literal .nil)) (.literal (.bit false))
  .branch .arg (.mk (.fst .outer) (.literal (.bit true)))
    (.branch (.snd tag) miss hit)

def readBody : T :=
  let w := T.app (.lam reverseCode) (.mk (.fst .arg) (.literal .nil))
  .app (.lam decideBody) (.app (.literal (.pair parser .nil)) (.mk (.snd .arg) w))

def code := T.pair readBody .nil
def divisor {A : Type} : Outcome N A → Option (Divisor N)
  | .factor d h => some ⟨d,h⟩
  | _ => none

abbrev Answer (k N : ℕ) := Option (Outcome N (record k N) × List Bool)
def returned (k N : ℕ) (w : List Bool) : Answer k N → T × Bool
  | none => (buffer k N w,true)
  | some (o,_) => (reportedTree (divisor o),false)

theorem decide_run {q : Answer k N} {v : T} (h : Result k N q v) (w : List Bool) :
    Within decideBody (frame decideBody v (.pair (buffer k N w) code))
      (.pair (returned k N w q).1 (.bit (returned k N w q).2)) 26 := by
  let ρ := frame decideBody v (.pair (buffer k N w) code)
  have a : Within .arg ρ v 2 := Within.arg
  cases q with
  | none =>
    change v=.nil at h
    rw [h] at a
    exact (Within.no a (Within.mk Within.outer.left Within.literal)).mono (by decide)
  | some z =>
    obtain ⟨o,t⟩ := z
    obtain ⟨u,rfl,x,y,rfl,hx,_⟩ := h
    have t0 := a.left.left.fst.snd
    have d := a.left.left.snd.fst
    cases o with
    | failed =>
      rw [show x.left=.tag 0 from hx.1] at t0
      exact (Within.yes a (Within.no t0 Within.literal)).mono (by decide)
    | row u =>
      rw [show x.left=.tag 1 from hx.1] at t0
      exact (Within.yes a (Within.no t0 Within.literal)).mono (by decide)
    | factor z ok =>
      rw [show x.left=.tag 2 from hx.1] at t0
      rw [show x.right.left=num z from hx.2.1] at d
      exact (Within.yes a (Within.yes t0 (Within.mk (Within.mk d Within.literal)
        Within.literal))).mono (by decide)

def visits (k N n : ℕ) := bill k N+24*n+70
variable [NeZero N] (r : Ready k N)

theorem parse (w : List Bool) :
    let y := returned k N w ((reader r).read w)
    Call code (buffer k N w) (.pair y.1 (.bit y.2)) (visits k N w.length) := by
  obtain ⟨v,p,h⟩ := receipt r w
  let ρ := T.pair (buffer k N w) code
  have a : Within .arg ρ (buffer k N w) 2 := Within.arg
  have m := reverse w.reverse [] ρ
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at m
  have g := Within.app Within.lam (Within.mk a.left Within.literal) m
  have u := Within.app Within.literal (Within.mk a.right g) p
  exact ⟨readBody,.nil,rfl,(Within.app Within.lam u (decide_run h w)).mono (by unfold visits;omega)⟩

end BitTape.Opening
#print axioms BitTape.Opening.parse
