module

public import BitYPrivateCaptureBudget

@[expose] public section

/-! Enter private capture once. The first draw selects the shared
pair and can return a factor before the raw controller is entered. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (guard)
open PrivateWordProduct (Records)
open MainPrivateScreenScan (Caps Counts zeroCounts)
open FairCursorLaw (Cursor)
open KalaiClassLaw (Reduced)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev CapturedReply (N : ℕ) := Option (BitPrivateCapture.Captured N) × List Bool

inductive CaptureStart (N : ℕ) where
  | stop : CapturedReply N → CaptureStart N
  | enter : PairCode → List Bool → CaptureStart N

def captureStart {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N))) (w : List Bool) : CaptureStart N :=
  match draw w with
  | (none,t) => .stop (none,t)
  | (some x,t) =>
    let I := PairCode.ofAccepted x
    match guard N I.a with
    | some d => .stop (some (I.a,.factor d []),t)
    | none => .enter I t

def share {N : ℕ} (a : ℕ) (reply : CaptureReply N) : CapturedReply N :=
  (reply.1.map (fun out => (a,out)),reply.2)

theorem capture_source {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N)))
    (screen : BitPrivateDirectDriver.Screen N) (caps : Caps) (fuel : ℕ) (w : List Bool) :
    BitPrivateCapture.run draw screen caps fuel w =
      match captureStart draw w with
      | .stop ans => ans
      | .enter I t => share I.a (captureWalk caps.rows (captureSlotValue draw screen I) fuel 0 zeroCounts t) := by
  unfold BitPrivateCapture.run captureStart
  rcases draw w with ⟨out,t⟩
  cases out with
  | none => rfl
  | some x =>
    dsimp only
    cases e : guard N (PairCode.ofAccepted x).a with
    | some d => rfl
    | none =>
      simp only [capture_walk_source]
      let I := PairCode.ofAccepted x
      have forward : BitPrivateCapture.forward (fun out rest => (some (I.a,out),rest))
          (BitPrivateCapture.body draw screen caps I fuel 0 zeroCounts (fun o s => (some o,s)) t) =
        BitPrivateCapture.body draw screen caps I fuel 0 zeroCounts (fun out rest => (some (I.a,out),rest)) t :=
        BitPrivateCapture.body_forward draw screen caps I fuel 0 zeroCounts _ _ t
      rw [←forward]
      cases BitPrivateCapture.body draw screen caps (PairCode.ofAccepted x) fuel 0 zeroCounts
        (fun o t => (some o,t)) t with
      | mk option rest => cases option <;> rfl

def capturedTape {N : ℕ} (rows : Records → T) (r : CapturedReply N) : T :=
  .pair (match r.1 with
    | none => .nil
    | some (a,x) => .pair (.pair (num a) (privateTree rows x)) .nil) (.bits r.2)

def startTree {N : ℕ} (rows : Records → T) : CaptureStart N → T
  | .stop r => .pair .nil (capturedTape rows r)
  | .enter p tail => .pair (.tag 1) (.pair (pairCodeTree p) (.bits tail))

def shareBody : T :=
  let opt := T.fst .arg
  let payload := T.mk (.mk .outer (.fst opt)) (.literal .nil)
  .branch opt .arg (.mk payload (.snd .arg))

theorem share_counted {N : ℕ} (rows : Records → T) (a : ℕ) (r : CaptureReply N) :
    Within shareBody (.pair (captureTape rows r) (.pair shareBody (num a))) (capturedTape rows (share a r)) 30 := by
  obtain ⟨o,t⟩ := r
  cases o with
  | none => exact (Within.no Within.arg.left Within.arg).mono (by decide)
  | some p =>
    exact (Within.yes Within.arg.left
      (Within.mk (Within.mk (Within.mk Within.outer Within.arg.left.left) Within.literal) Within.arg.right)).mono
      (by decide)

def captureContinue (zero : T) : T :=
  let result := T.snd .arg
  let I := T.fst result
  let tail := T.snd result
  let opts := T.snd (.snd (.snd .outer))
  let builder := T.fst opts
  let fuel := T.fst (.snd opts)
  let cap := T.snd (.snd opts)
  let slot := T.app builder I
  let controllerFn := T.mk (.literal controller) (.mk slot cap)
  let controllerArg := T.mk fuel (.mk (.literal (num 0)) (.mk (.literal zero) tail))
  let finish := T.mk (.literal shareBody) (.fst I)
  .branch (.fst .arg) result (.app finish (.app controllerFn controllerArg))

def captureCode (zero : T) : T :=
  .app (.lam (captureContinue zero)) (.app (.fst .outer) .arg)

def captureEnv (zero init builder : T) (fuel cap : ℕ) (w : List Bool) : T :=
  .pair (.bits w) (.pair (captureCode zero) (.pair init (.pair builder (.pair (num fuel) (num cap)))))

theorem capture_code_counted {N : ℕ} [NeZero N] (rows : Records → T) (counts : Counts → T)
    (draw : Cursor (Option (Reduced N))) (screen : BitPrivateDirectDriver.Screen N) (caps : Caps)
    (code builder : T) (slot : PairCode → T) (fuel W ordinary i j : ℕ) (w : List Bool)
    (width : fuel.size≤W)
    (init : Call code (.bits w) (startTree rows (captureStart draw w)) i)
    (build : ∀ I, Call builder (pairCodeTree I) (slot I) j)
    (countsOK : ∀ c, (counts c).right.right.left=num c.rows)
    {cost : PairCode → ℕ → Counts → List Bool → ℕ} {valid : Counts → Prop} {reserve : Counts → ℕ}
    (zero : valid zeroCounts)
    (quota : ∀ I, CaptureQuota (captureSlotValue draw screen I) (cost I) valid reserve)
    (slotRun : ∀ I b c t, valid c → Call (slot I) (controllerSlotInput counts b c t)
      (captureStepTree rows counts (captureSlotValue draw screen I b c t)) (ordinary+cost I b c t)) :
    Within (captureCode (counts zeroCounts)) (captureEnv (counts zeroCounts) code builder fuel caps.rows w)
      (capturedTape rows (BitPrivateCapture.run draw screen caps fuel w))
      (i+j+(fuel+1)*controlCharge caps.rows W ordinary+reserve zeroCounts+170) := by
  let zeroTree := counts zeroCounts
  let base := captureEnv zeroTree code builder fuel caps.rows w
  have input : Within .arg base (.bits w) 2 := Within.arg
  have initFn : Within (.fst .outer) base code 4 := Within.outer.left
  have first := init.run initFn input
  rw [capture_source]
  cases started : captureStart draw w with
  | stop answer =>
    rw [started] at first
    have after : Within (captureContinue zeroTree)
        (.pair (startTree rows (.stop answer)) (.pair (captureContinue zeroTree) base))
        (capturedTape rows answer) 7 := Within.no Within.arg.left Within.arg.right
    exact (Within.app Within.lam first after).mono (by omega)
  | enter I tail =>
    rw [started] at first
    let env := T.pair (startTree (N := N) rows (.enter I tail)) (.pair (captureContinue zeroTree) base)
    have arg : Within .arg env (startTree (N := N) rows (.enter I tail)) 2 := Within.arg
    have getI : Within (.fst (.snd .arg)) env (pairCodeTree I) 4 := arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits tail) 4 := arg.right.right
    have shared : Within (.fst (.fst (.snd .arg))) env (num I.a) 5 := getI.fst
    have getBuilder : Within (.fst (.snd (.snd (.snd .outer)))) env builder 7 := Within.outer.right.right.right.left
    have getFuel : Within (.fst (.snd (.snd (.snd (.snd .outer))))) env (num fuel) 8 := Within.outer.right.right.right.right.left
    have cap : Within (.snd (.snd (.snd (.snd (.snd .outer))))) env (num caps.rows) 8 := Within.outer.right.right.right.right.right
    have getSlot := (build I).run getBuilder getI
    have run := controller_counted rows counts (slot I) caps.rows W ordinary (quota I) countsOK (slotRun I)
      fuel 0 (by simpa only [Nat.zero_add] using width) zeroCounts zero tail
    have controllerCall := Within.app (Within.mk (Within.literal (y := controller)) (Within.mk getSlot cap))
      (Within.mk getFuel (Within.mk (Within.literal (y := num 0)) (Within.mk (Within.literal (y := zeroTree)) tape))) run
    have finish := Within.app (Within.mk (Within.literal (y := shareBody)) shared) controllerCall
      (share_counted rows I.a _)
    exact (Within.app Within.lam first (Within.yes arg.left finish)).mono (by omega)

end BitYPrivate
