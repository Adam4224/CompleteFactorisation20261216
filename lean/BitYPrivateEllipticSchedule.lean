module

public import BitYPrivateEllipticTrials
public import BitYPreSchedule

@[expose] public section

/-! Compute the exact elliptic schedule once at a cofactor.
The two large numeric counters remain binary inputs to the loops. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYFeasible BitYPre
open BitYSeed (Bounded)
open GuardedCantorRecognition (cutoffBits)
open GuardedEllipticStages (upper)
open BitScreenArithmeticCursor (scheduledInput firstInput trialInput)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

structure FastArgs where
  n : ℕ
  y : ℕ
  L : ℕ
  B : ℕ

def FastArgs.input (s : FastArgs) : T :=
  .pair (num s.n) (.pair (num s.y) (.pair (num s.L) (num s.B)))

def FastArgs.width (s : FastArgs) : ℕ := s.n.size+s.y.size+s.L.size+s.B.size

def FastArgs.schedule (s : FastArgs) : T :=
  .pair (num (FastEllipticSchedule.trials s.n s.y s.L))
    (.pair (tripleConfig s.n s.n.size (s.B^4))
      (.pair (num s.n) (.pair (num (FastEllipticSchedule.width s.y)) (num (upper s.y)))))

theorem fast_schedule : Fast FastArgs.input FastArgs.width FastArgs.schedule := by
  let e := FastArgs.input
  let w := FastArgs.width
  have n : Num e w FastArgs.n := ⟨Small.scale.mono (fun s => by dsimp [w,FastArgs.width]; omega),Fast.input.left⟩
  have y : Num e w FastArgs.y := ⟨Small.scale.mono (fun s => by dsimp [w,FastArgs.width]; omega),Fast.input.right.left⟩
  have L : Num e w FastArgs.L := ⟨Small.scale.mono (fun s => by dsimp [w,FastArgs.width]; omega),Fast.input.right.right.left⟩
  have B : Num e w FastArgs.B := ⟨Small.scale.mono (fun s => by dsimp [w,FastArgs.width]; omega),Fast.input.right.right.right⟩
  have u : Num e w (fun s => cutoffBits s.y) := BitYSeed.root (y.size.mul y.size.size)
  have uBound : Bounded e w (fun s => cutoffBits s.y) :=
    ⟨u,y.width.mono (fun _ => cutoffBits_le _)⟩
  have cap : Num e w (fun s => FastEllipticSchedule.width s.y) :=
    (((((Bounded.const 7071).mul uBound).add (.const 10000)).sub (.const 1)).div (.const 10000)).power
  have tPow := (((((Bounded.const 500021213).mul uBound).add (.const 707100000)).sub (.const 1)).div (.const 707100000)).power
  have count : Num e w (fun s => FastEllipticSchedule.trials s.n s.y s.L) :=
    ((((n.size.add y.size).add (.const 1)).power 2).mul L).mul tPow
  have U : Num e w (fun s => upper s.y) := (y.add (.const 1)).add (((Num.const 4).mul y).sqrt)
  exact count.fast.pair ((n.fast.pair (n.size.fast.pair (B.power 4).fast)).pair (n.fast.pair (cap.fast.pair U.fast)))

noncomputable def scheduledAfter : T :=
  let metadata := T.snd .arg
  let config := T.fst metadata
  let n := T.fst (.snd metadata)
  let width := T.fst (.snd (.snd metadata))
  let U := T.snd (.snd (.snd metadata))
  let test := T.snd (.snd .outer)
  let p := T.mk config (.mk n (.mk width (.mk U test)))
  let trial := T.mk (.literal ellipticTrial) p
  let loop := T.mk (.literal trialLoop) trial
  .app loop (.mk (.fst .arg) (.snd (.fst .outer)))

noncomputable def scheduledCode : T :=
  .app (.lam scheduledAfter) (.app (.lam (BitYSeed.body fast_schedule)) (.fst .arg))

noncomputable def scheduledPrice (s : FastArgs) (fee : ℕ) : ℕ :=
  trialsCharge (FastEllipticSchedule.trials s.n s.y s.L)
    (oneTrialPrice s.n s.y (FastEllipticSchedule.width s.y) (s.B^4) fee)+
    (s.width+2)^BitYSeed.exp fast_schedule+70

theorem scheduled_counted (s : FastArgs) (big : 1<s.n) (test : ℕ → Bool) {fn : T} {fee : ℕ}
    (tests : ∀ r≤FastEllipticSchedule.width s.y+1, Call fn (num r) (.bit (test r)) fee) (w : List Bool) :
    letI : NeZero s.n := ⟨by omega⟩
    Within scheduledCode (.pair (.pair s.input (.bits w)) (.pair scheduledCode fn))
      (divisorTape (scheduledInput s.n test s.B s.y s.L w)) (scheduledPrice s fee) := by
  letI : NeZero s.n := ⟨by omega⟩
  let env := T.pair (.pair s.input (.bits w)) (.pair scheduledCode fn)
  let bodyEnv := T.pair s.schedule (.pair scheduledAfter env)
  let scheduleBody := BitYSeed.body fast_schedule
  have input : Within (.fst .arg) env s.input 3 := Within.arg.left
  have info := Within.app Within.lam input (BitYSeed.priced fast_schedule s (.pair scheduleBody env))
  let width := FastEllipticSchedule.width s.y
  let rounds := FastEllipticSchedule.trials s.n s.y s.L
  have count : Within (.fst .arg) bodyEnv (num rounds) 3 := Within.arg.left
  have config : Within (.fst (.snd .arg)) bodyEnv (tripleConfig s.n s.n.size (s.B^4)) 4 := Within.arg.right.left
  have n : Within (.fst (.snd (.snd .arg))) bodyEnv (num s.n) 5 := Within.arg.right.right.left
  have cap : Within (.fst (.snd (.snd (.snd .arg)))) bodyEnv (num width) 6 := Within.arg.right.right.right.left
  have bound : Within (.snd (.snd (.snd (.snd .arg)))) bodyEnv (num (upper s.y)) 6 := Within.arg.right.right.right.right
  have testRep : Within (.snd (.snd .outer)) bodyEnv fn 5 := Within.outer.right.right
  have tape : Within (.snd (.fst .outer)) bodyEnv (.bits w) 5 := Within.outer.left.right
  have f := Within.mk (Within.literal (y := ellipticTrial))
    (Within.mk config (Within.mk n (Within.mk cap (Within.mk bound testRep))))
  have loop := Within.mk (Within.literal (y := trialLoop)) f
  have p := trial_loop_counted (trialInput s.n test s.y width (s.B^4))
    (elliptic_trial_call big test s.y width (s.B^4) tests) rounds w
  refine (Within.app Within.lam info (Within.app loop (Within.mk count tape) p)).mono ?_
  dsimp only [rounds,width]
  unfold scheduledPrice
  omega

end BitYPrivate
