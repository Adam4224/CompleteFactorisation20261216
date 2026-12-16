module

public import BitTapeEllipticPath
import all BitYPrivateEllipticTrial

@[expose] public section

/-! Decode a reached triple, guard its discriminant, and initialize
the scan only on the unit branch. The trial counter survives unchanged. -/
noncomputable section
namespace BitTape.Elliptic
open BitXCode BitYCost BitYPre BitYPrivate
open GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStreaming (scan trialStream)
open GuardedEllipticStages (upper)
open NativeLiteralPrimeTest (test)
open TreeIO (width)
open ReachedFastTrialDraft (trialResult)
open private checked_reported triple_residue from BitYPrivateEllipticTrial
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000
variable {n : ℕ}

def saved (n y w s count : ℕ) :=
  T.pair (num count) (.pair (tripleConfig n n.size s)
    (.pair (num n) (.pair (num w) (num (upper y)))))

def guarded : T :=
  let ctx := T.fst (.fst .outer)
  let tr := T.fst (.snd (.fst .outer))
  let params := T.snd (.snd ctx)
  let n := T.fst params
  let w := T.fst (.snd params)
  let U := T.snd (.snd params)
  let run := T.mk (.mk (.app succCode w) (.mk (.literal (num 0)) (.snd tr)))
    (.mk n (.mk (.fst tr) (.mk U ctx)))
  let failed := T.mk (.mk ctx (.literal .nil)) (.literal .nil)
  .branch (.fst .arg)
    (.branch (.fst (.snd .arg)) failed (.mk run (.literal (.bit true))))
    (stopCode ctx n .arg)

def introBody : T :=
  let ctx := T.fst .arg
  let n := T.fst (.snd (.snd ctx))
  let digit := T.snd .arg
  let checked := T.app (.lam discBody) (.mk n (.fst digit))
  .branch digit (.mk (.mk ctx (.literal .nil)) (.literal .nil)) (.app (.lam guarded) checked)
def introCode := T.pair introBody .nil

def initial (ctx : T) (y w : ℕ) (b : GuardedEllipticTrial.Draw (ZMod n)) : T × Bool :=
  match GenusTwoCompositeDraw.test b.curve.Δ with
  | .zero => (endScan (n:=n) ctx .invalid,false)
  | .factor d => (endScan (n:=n) ctx (.factor d),false)
  | .unit => (atScan ctx b.A (upper y) (w+1) 0 b.raw,true)

def launch (n : ℕ) [NeZero n] (y w s count : ℕ) : Option (FastEllipticBits.Triple n) → T × Bool
  | none => (answer (n:=n) (saved n y w s count) none,false)
  | some b => initial (saved n y w s count) y w (FastEllipticBits.drawEquiv n b)

def introCost (n w : ℕ) :=
  (n.size+2)^BitYSeed.exp discriminant_fast+reportCost n+15*w.size+230

open Classical in
theorem intro_run [NeZero n] (big : 1<n) (y w s count : ℕ)
    (v : Option (FastEllipticBits.Triple n)) :
    let out := launch n y w s count v
    Call introCode (drawn (saved n y w s count) v) (.pair out.1 (.bit out.2)) (introCost n w) := by
  intro out
  let ctx := saved n y w s count
  let env := TreeIO.frame introBody (drawn ctx v) .nil
  have arg : Within .arg env (drawn ctx v) 2 := Within.arg
  cases v with
  | none =>
    exact Call.body ((Within.no arg.right ((arg.left.mk Within.literal).mk Within.literal)).mono
      (by unfold introCost; omega))
  | some z =>
    let u := CurveInput.mk n big z
    let a := u.draw
    let ρ := TreeIO.frame introBody (drawn ctx (some z)) .nil
    have nn : Within (.fst (.snd (.snd (.fst .arg)))) ρ (num n) 6 := arg.left.right.right.left
    have disc := Within.app Within.lam (Within.mk nn arg.right.left)
       (BitYSeed.priced discriminant_fast u (.pair discBody ρ))
    let g := TreeIO.frame guarded (resultTree T.bit (guardResult a.curve.Δ)) ρ
    have top : Within .arg g (resultTree T.bit (guardResult a.curve.Δ)) 2 := Within.arg
    have cc : Within (.fst (.fst .outer)) g ctx 5 := Within.outer.left.left
    have nz := cc.right.right.left
    have go : Within guarded g (.pair (initial ctx y w a).1 (.bit (initial ctx y w a).2))
        (reportCost n+15*w.size+150) := by
      unfold initial
      unfold guardResult at top
      cases ha : GenusTwoCompositeDraw.test a.curve.Δ with
      | factor d =>
        rw [ha] at top
        have stop := stop_run (.factor d) cc nz top
        exact (Within.yes top.left stop).mono (by omega)
      | zero =>
        rw [ha] at top
        exact (Within.no top.left (Within.no top.right.left ((cc.mk Within.literal).mk Within.literal))).mono
          (by omega)
      | unit =>
        rw [ha] at top
        have A : Within (.fst (.fst (.snd (.fst .outer)))) g (residue n a.A) 7 := by
          change Within _ _ (residue n (z.1.val : ZMod n)) _
          rw [← triple_residue big]
          exact Within.outer.left.right.left.left
        have P : Within (.snd (.fst (.snd (.fst .outer)))) g (affineTree a.raw) 7 := by
          change Within _ _ (.pair (residue n (z.2.1.val : ZMod n)) (residue n (z.2.2.val : ZMod n))) _
          rw [← triple_residue big,← triple_residue big]
          exact Within.outer.left.right.left.right
        have init := (succ_apply cc.right.right.right.left).mk ((Within.literal (y:=num 0)).mk P)
        have ready := init.mk (nz.mk (A.mk (cc.right.right.right.right.mk cc)))
        exact (Within.no top.left (Within.yes top.right.left (ready.mk Within.literal))).mono (by omega)
    refine Call.body ((Within.yes arg.right (Within.app Within.lam disc go)).mono ?_)
    unfold introCost
    dsimp only [CurveInput.width,u]
    omega

def introRoom (n y w z : ℕ) := payloadRoom n z + allowance n (w+1) (upper y) z + introCost n w

theorem launch_width [NeZero n] (big : 1<n) (y w s count : ℕ) (v : Option (FastEllipticBits.Triple n)) :
    width (launch n y w s count v).1 ≤ allowance n (w+1) (upper y) (width (saved n y w s count)) := by
  cases v with
  | none => exact (answer_width (saved n y w s count) (none : Option (SmallFactorBranch.Divisor n))).trans (by unfold allowance;omega)
  | some z =>
    let a := FastEllipticBits.drawEquiv n z
    rw [launch,initial]
    cases ha : GenusTwoCompositeDraw.test (FastEllipticBits.drawEquiv n z).curve.Δ with
    | factor d => exact fitsEnd (n:=n) _ _ _ (.factor d)
    | zero => exact fitsEnd (n:=n) _ _ _ .invalid
    | unit => exact fits big _ a.A (upper y) (w+1) (w+1) 0 (by omega) a.raw


open TreeIO (width state)
open ReachedFastTrialDraft (trialResult)
open BitScreenArithmeticCursor (trialInput tripleInput)
open SmallFactorStreamedTrials (transform thenRead ret)

set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable [NeZero n]

def unit (n y w z : ℕ) := TreeIO.fee program (scanRoom n (w+1) (upper y) z)
def runScan := TreeIO.loop program

theorem run_scan (big : 1<n) (y w s count : ℕ) (v : Option (FastEllipticBits.Triple n)) :
    let u := launch n y w s count v
    let ctx := saved n y w s count
    runScan.Exec (state u.1 u.2) (state (answer ctx (trialResult test y w v)) false)
      ((w+2)*unit n y w (width ctx)+1) := by
  intro u ctx
  have exit (t : T) : runScan.Exec (state t false) (state t false)
      ((w+2)*unit n y w (width ctx)+1) :=
    (Block.exit (TreeIO.body program) (i:=.second) (m:=state t false) rfl).mono (by omega)
  cases v with
  | none => exact exit _
  | some v =>
    let a := FastEllipticBits.drawEquiv n v
    have fin : answer ctx (trialResult test y w (some v)) =
        endScan ctx (trialStream test y w a) := congrArg (answer ctx) (checked_reported _)
    rw [fin]
    change runScan.Exec (state (initial ctx y w a).1 (initial ctx y w a).2)
      (state (endScan ctx (trialStream test y w a)) false) _
    unfold initial trialStream
    cases ha : GenusTwoCompositeDraw.test a.curve.Δ with
    | factor d => exact exit _
    | zero => exact exit _
    | unit => exact TreeIO.pay (path big ctx a.A y (w+1) (w+1) 0 (by omega) a.raw)

def trial := draw.seq (((TreeIO.body introCode).seq runScan).draw)

def trialPrice (n y w s count : ℕ) :=
  let ctx := saved n y w s count
  drawPrice n s ctx + 1 + (TreeIO.fee introCode (introRoom n y w (width ctx)) + 1 +
    ((w+2)*unit n y w (width ctx)+1))

theorem trial_exec (big : 1<n) (y w s count : ℕ) {l t : List Bool} {d : Option (SmallFactorBranch.Divisor n)}
    (h : trialInput n test y w s l=some (d,t)) :
    let ctx := saved n y w s count
    ∃ u, l=u++t ∧ trial.Exec (state (before n s ctx) true) (state (answer ctx d) false) u
      (trialPrice n y w s count) := by
  intro ctx
  unfold trialInput transform thenRead at h
  cases he : tripleInput n n.size s l with
  | none => rw [he] at h;cases h
  | some a =>
    obtain ⟨v,r⟩ := a
    rw [he] at h
    change some (trialResult test y w v,r) = some (d,t) at h
    cases h
    obtain ⟨u,eq,run⟩ := draw_exec n s ctx he
    have step := fire (intro_run big y w s count v)
      (show _≤ introRoom n y w (width ctx) from Nat.add_le_add_right
        (Nat.add_le_add (width_drawn ctx v) (launch_width big y w s count v)) _)
    have pr := run.seq (step.seq (run_scan big y w s count v)).draw
    rw [List.append_nil] at pr
    exact ⟨u,eq,pr⟩

end BitTape.Elliptic
#print axioms BitTape.Elliptic.trial_exec
