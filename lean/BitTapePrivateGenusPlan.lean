module

public import BitTapePrivateGenusBoot

@[expose] public section

/-! Dispatch a small cofactor after the ascending divisor scan. The
branch marker says whether the prescribed packets need only be drained. -/
noncomputable section
namespace BitTape.Private.Genus
open BitXCode (T num eqCode)
open BitYCost (Within Call)
open BitYPre (outcomeTree prepareTree optionTree reportedTree powerTree)
open SmallFactorDispatcher (Outcome)
open SmallFactorPreparation (Step)
open TreeIO (width)
set_option maxHeartbeats 5000000
set_option maxRecDepth 28000

def decided {a : ℕ} : Step a → Option (Outcome a)
  | .one h=>some (.one h)
  | .prime h=>some (.prime h)
  | .divide d=>some (.divide d)
  | .compress p=>some (.compress p)
  | .curves ..=>none

def planned {a : ℕ} (s : Step a) := (decided s).elim T.nil outcomeTree

def prepRequest (a z c : ℕ) := T.pair (reportedTree (SmallFactorPreparation.trialDivisor a z)) (params a z c)

def response (tag : ℕ) (y : T) := T.mk (.literal (.tag tag)) (.mk y (.literal .nil))
def returns (x : T) (on : Bool) := T.mk x (.literal (.bit on))

noncomputable def prepBody : T :=
  let a := T.fst (.snd .arg)
  let opt := T.fst .arg
  let isOne := T.app (.app eqCode a) (.literal (num 1))
  let prime := T.app (.lam (BitYArithmetic.testBody NativeLiteralPrimeTest.constant)) a
  let power := T.app YPrograms.code.SmallFactorPreparation.power a
  let yes := T.app (.lam (.branch .arg (returns (.literal .nil) false) (returns (response 3 (.fst .arg)) true))) power
  let noDiv := T.branch prime yes (returns (response 1 (.literal .nil)) true)
  .branch isOne (.branch opt noDiv (returns (response 2 (.fst opt)) true)) (returns (response 0 (.literal .nil)) true)

noncomputable def prepCode := T.pair prepBody .nil

def prepVisits (a : ℕ) := BitYArithmetic.primePrice a.size+BitYPre.powerSearchCost a.size+400

theorem prep_call (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {a : ℕ} (pos : 0<a) (z c : ℕ) :
    let s := SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a z pos
    Call prepCode (prepRequest a z c) (.pair (planned s) (.bit (decided s).isSome)) (prepVisits a) := by
  dsimp only
  apply Call.body
  let e := TreeIO.frame prepBody (prepRequest a z c) .nil
  have v : Within .arg e (prepRequest a z c) 2 := .arg
  have n : Within (.fst (.snd .arg)) e (num a) 4 := v.right.left
  have eq := BitYPre.eq_apply n (Within.literal (y:=num 1))
  have lim : min a.size (1:ℕ).size≤1 := (min_le_right _ _).trans (by decide)
  by_cases one : a=1
  · rw [SmallFactorLiteralPrepare.prepareWith,dite_eq_left one]
    rw [decide_eq_true one] at eq
    have h := Within.mk (ρ:=e) (Within.mk (Within.literal (y:=T.tag 0))
      (Within.mk (Within.literal (y:=.nil)) (Within.literal (y:=.nil))))
      (Within.literal (y:=T.bit true))
    refine (eq.yes h).mono ?_
    unfold prepVisits
    omega
  · rw [SmallFactorLiteralPrepare.prepareWith,dite_eq_right one]
    rw [decide_eq_false one] at eq
    have opt := v.left
    cases d : SmallFactorPreparation.trialDivisor a z with
    | some d =>
      rw [d] at opt
      have ret := Within.mk (Within.mk (Within.literal (y:=T.tag 2)) (Within.mk opt.left (Within.literal (y:=.nil))))
        (Within.literal (y:=T.bit true))
      refine (eq.no (opt.yes ret)).mono ?_
      unfold prepVisits
      omega
    | none =>
      rw [d] at opt
      let f := BitYArithmetic.testBody NativeLiteralPrimeTest.constant
      obtain ⟨m,bound,tr⟩ := BitYArithmetic.test_counted NativeLiteralPrimeTest.constant a (.pair f e)
      have tr' : Within f (.pair (num a) (.pair f e))
          (.bit (NativeLiteralPrimeTest.test a)) m := BitYCost.exact_cost tr
      have prime := Within.app (b:=f) Within.lam n tr'
      have pow : Within (.app YPrograms.code.SmallFactorPreparation.power (.fst (.snd .arg))) e
          (optionTree ((SmallFactorPreparation.power a).map powerTree)) (4+BitYPre.powerSearchCost a.size) :=
        (BitYPre.first_power_counted n).mono (by unfold BitYPre.powerSearchCost; omega)
      by_cases tested : NativeLiteralPrimeTest.test a=true
      · rw [dite_eq_left tested]
        rw [tested] at prime
        have ret := Within.mk (ρ:=e) (Within.mk (Within.literal (y:=T.tag 1))
          (Within.mk (Within.literal (y:=.nil)) (Within.literal (y:=.nil)))) (Within.literal (y:=T.bit true))
        refine (eq.no (opt.no (prime.yes ret))).mono ?_
        unfold prepVisits BitYArithmetic.primePrice
        omega
      · rw [dite_eq_right tested]
        have test0 : NativeLiteralPrimeTest.test a=false := Bool.eq_false_iff.mpr tested
        rw [test0] at prime
        cases p : SmallFactorPreparation.power a with
        | none =>
          rw [p] at pow
          have sub := Within.app (b:=.branch .arg (returns (.literal .nil) false) (returns (response 3 (.fst .arg)) true)) Within.lam pow (Within.no (i:=2) Within.arg
            (Within.mk (Within.literal (y:=.nil)) (Within.literal (y:=.nil))))
          refine (eq.no (opt.no (prime.no sub))).mono ?_
          unfold prepVisits BitYArithmetic.primePrice
          omega
        | some p =>
          rw [p] at pow
          have sub := Within.app (b:=.branch .arg (returns (.literal .nil) false) (returns (response 3 (.fst .arg)) true)) Within.lam pow (Within.yes (i:=2) Within.arg
            (Within.mk (Within.mk (Within.literal (y:=T.tag 3)) (Within.mk Within.arg.left (Within.literal (y:=.nil))))
              (Within.literal (y:=T.bit true))))
          refine (eq.no (opt.no (prime.no sub))).mono ?_
          unfold prepVisits BitYArithmetic.primePrice
          omega

end BitTape.Private.Genus
