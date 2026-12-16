module

public import BitTapeEllipticDraw
public import BitYPrivateFastPrice
import all BitYPrivateEllipticTrial

@[expose] public section

/-! One local invocation per visited integer. The stored outer context
does not grow with the scan or the number of trials. -/
noncomputable section
namespace BitTape.Elliptic

open BitXCode BitYCost BitYPre BitYPrivate
open GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStreaming (scan runPrime)
open GuardedEllipticStages (upper)
open BitCantorDenseTrial (reported)
open NativeLiteralPrimeTest (test)
open TreeIO (width)
open private affine_result_rep from BitYPrivateEllipticTrial
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
variable {n : ℕ}

def answer (ctx : T) (d : Option (SmallFactorBranch.Divisor n)) :=
  T.pair ctx (reportedTree d)
def endScan (ctx : T) (z : Result (RawPoint (ZMod n))) := answer ctx (reported n z)

def atScan (ctx : T) (A : ZMod n) (U count r : ℕ) (P : RawPoint (ZMod n)) :=
  T.pair (ellipticScanInput count r P) (ellipticScanParams A U ctx)

def primeTest := T.pair (BitYArithmetic.testBody NativeLiteralPrimeTest.constant) .nil

def check : T :=
  let r := T.fst (.snd (.fst .arg))
  let P := T.snd (.snd (.fst .arg))
  let n := T.fst (.snd .arg)
  let A := T.fst (.snd (.snd .arg))
  let U := T.fst (.snd (.snd (.snd .arg)))
  let repetitions := T.app (.app logCode r) U
  let onePrime := T.app (.mk (.literal primeLoop) (.mk n (.mk A r))) (.mk repetitions P)
  .branch (.app (.literal primeTest) r) (pointOk P) onePrime

def stage (A : ZMod n) (U r : ℕ) (P : RawPoint (ZMod n)) :=
  if test r then runPrime A r (Nat.log r U) P else .ok P

theorem stage_scan (A : ZMod n) (y count r : ℕ) (P : RawPoint (ZMod n)) :
    scan A test y (count+1) r P =
      (stage A (upper y) r P).bind (scan A test y count (r+1)) := by
  rw [scan,stage]
  split
  · cases runPrime A r (Nat.log r (upper y)) P <;> rfl
  · rfl

theorem check_run (big : 1<n) (ctx : T) (A : ZMod n) (U R count r : ℕ) (hr : r≤R)
    (P : RawPoint (ZMod n)) (ρ : T) :
    Within check (.pair (atScan ctx A U count r P) ρ) (resultTree affineTree (stage A U r P))
      (ellipticRound n R U (nativeCap R)) := by
  let env := T.pair (atScan ctx A U count r P) ρ
  have arg : Within .arg env (atScan ctx A U count r P) 2 := Within.arg
  have rr : Within (.fst (.snd (.fst .arg))) env (num r) 5 := arg.left.right.left
  have pp : Within (.snd (.snd (.fst .arg))) env (affineTree P) 5 := arg.left.right.right
  have nn : Within (.fst (.snd .arg)) env (num n) 4 := arg.right.left
  have aa : Within (.fst (.snd (.snd .arg))) env (residue n A) 5 := arg.right.right.left
  have uu : Within (.fst (.snd (.snd (.snd .arg)))) env (num U) 6 := arg.right.right.right.left
  have b := (native_call hr .nil).run Within.literal rr
  unfold stage
  cases h : test r with
  | false =>
    rw [h] at b
    refine (b.no (Within.literal.mk (pp.mk Within.literal))).mono ?_
    unfold ellipticRound
    omega
  | true =>
    rw [h] at b
    let e := Nat.log r U
    have reps := BitYMetadata.log_counted rr uu
    have fn := Within.mk (Within.literal (y:=primeLoop)) (Within.mk nn (Within.mk aa rr))
    have run := Within.app fn (Within.mk reps pp) (prime_loop_counted big A r e P)
    have freq : e*primeRound n r e≤U.size*primeRound n R U.size :=
      Nat.mul_le_mul (log_size r U) (prime_round_le hr (log_size r U))
    refine (b.yes run).mono ?_
    unfold ellipticRound
    dsimp only [e] at *
    omega

def stopCode (ctx n z : T) := T.mk (.mk ctx (.app (.mk (.literal reportBody) n) z)) (.literal .nil)
def nextBody : T :=
  let old := T.fst .outer
  let cfg := T.snd old
  let n := T.fst cfg
  let ctx := T.snd (.snd (.snd cfg))
  let count := T.fst (.fst old)
  let r := T.fst (.snd (.fst old))
  let Q := T.fst (.snd .arg)
  let resume := T.mk (.mk (.app predCode count) (.mk (.app succCode r) Q)) cfg
  .branch (.fst .arg) (.mk resume (.literal (.bit true))) (stopCode ctx n .arg)
def scanBody : T :=
  let ctx := T.snd (.snd (.snd (.snd .arg)))
  .branch (.fst (.fst .arg)) (.mk (.mk ctx (.literal .nil)) (.literal .nil)) (.app (.lam nextBody) check)
def program := T.pair scanBody .nil

def next (ctx : T) (A : ZMod n) (U count r : ℕ) (z : Result (RawPoint (ZMod n))) : T × Bool :=
  match z with
  | .ok Q => (atScan ctx A U count (r+1) Q,true)
  | .invalid => (endScan ctx z,false)
  | .factor _ => (endScan ctx z,false)

theorem stop_run {x u z env ctx : T} {i j l : ℕ} (s : Result (RawPoint (ZMod n)))
    (hx : Within x env ctx i) (hu : Within u env (num n) j)
    (hz : Within z env (resultTree affineTree s) l) :
    Within (stopCode x u z) env (.pair (endScan ctx s) (.bit false)) (i+j+l+reportCost n+8) := by
  have c := report_counted (n:=n) (affine_result_rep s)
  have y := Within.app (Within.mk (Within.literal (y:=reportBody)) hu) hz c
  exact ((hx.mk y).mk Within.literal).mono (by omega)

theorem next_run (ctx : T) (A : ZMod n) (U count r : ℕ) (P : RawPoint (ZMod n))
    (z : Result (RawPoint (ZMod n))) (ρ : T) :
    let v := next ctx A U count r z
    Within nextBody (TreeIO.frame nextBody (resultTree affineTree z) (.pair (atScan ctx A U (count+1) r P) ρ))
      (.pair v.1 (.bit v.2)) (reportCost n+15*(count+1).size+15*r.size+100) := by
  intro v
  let env := TreeIO.frame nextBody (resultTree affineTree z) (.pair (atScan ctx A U (count+1) r P) ρ)
  have arg : Within .arg env (resultTree affineTree z) 2 := Within.arg
  have old : Within (.fst .outer) env (atScan ctx A U (count+1) r P) 4 := Within.outer.left
  have stop := stop_run z old.right.right.right.right old.right.left arg
  cases z with
  | invalid => exact (Within.yes arg.left stop).mono (by omega)
  | factor d => exact (Within.yes arg.left stop).mono (by omega)
  | ok Q =>
    have pred := pred_visit old.left.left
    rw [Nat.add_sub_cancel] at pred
    have succ := succ_apply old.left.right.left
    have go := ((pred.mk (succ.mk arg.right.left)).mk old.right).mk (Within.literal (y:=.bit true))
    exact (Within.no arg.left go).mono (by omega)

def scanCost (n R U : ℕ) :=
  ellipticRound n R U (nativeCap R)+reportCost n+30*R.size+140

theorem advance (big : 1<n) (ctx : T) (A : ZMod n) (U R count r : ℕ)
    (hr : r+count+1≤R) (P : RawPoint (ZMod n)) :
    let v := next ctx A U count r (stage A U r P)
    Call program (atScan ctx A U (count+1) r P) (.pair v.1 (.bit v.2)) (scanCost n R U) := by
  intro v
  let e := TreeIO.frame scanBody (atScan ctx A U (count+1) r P) .nil
  have c : Within (.fst (.fst .arg)) e (num (count+1)) 4 := Within.arg.left.left
  have q := check_run big ctx A U R (count+1) r (by omega) P program
  have s := next_run ctx A U count r P (stage A U r P) program
  have := Nat.size_le_size (show r≤R by omega)
  have := Nat.size_le_size (show count+1≤R by omega)
  refine Call.body ((Within.positive c (Nat.succ_pos _) (Within.app Within.lam q s)).mono ?_)
  unfold scanCost
  omega

theorem stop (ctx : T) (A : ZMod n) (U R r : ℕ) (P : RawPoint (ZMod n)) :
    Call program (atScan ctx A U 0 r P) (.pair (endScan ctx (.ok P)) (.bit false)) (scanCost n R U) := by
  let e := TreeIO.frame scanBody (atScan ctx A U 0 r P) .nil
  have a : Within .arg e (atScan ctx A U 0 r P) 2 := Within.arg
  have c : Within (.fst (.fst .arg)) e .nil 4 := num_zero ▸ a.left.left
  refine Call.body ((Within.no c ((a.right.right.right.right.mk Within.literal).mk Within.literal)).mono ?_)
  unfold scanCost
  omega

end BitTape.Elliptic
#print axioms BitTape.Elliptic.advance
