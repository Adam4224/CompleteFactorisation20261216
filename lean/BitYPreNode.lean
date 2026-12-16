module

public import BitYPrePrepare
public import BitYPrePacketScan
public import BitYPreTrialPrice
public import BitYPreCutoff

@[expose] public section

/-! One reached preliminary cofactor. Even early decisions advance through
the reserved packets, while curve trials stop computing after their first hit. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost
open SmallFactorDispatcher (Outcome)
open SmallFactorStreamedTrials (scan tuple digitInput transform thenRead ret result scan_agrees)
open GuardedCantorRecognition (cutoff cutoffBits)

set_option maxRecDepth 12000

def outcomeTree {n : ℕ} : Outcome n → T
  | .one _ => .pair (.tag 0) (.pair .nil .nil)
  | .prime _ => .pair (.tag 1) (.pair .nil .nil)
  | .divide d => .pair (.tag 2) (.pair (num d.val) .nil)
  | .compress p => .pair (.tag 3) (.pair (powerTree p) .nil)
  | .exhausted _ => .pair (.tag 4) (.pair .nil .nil)

def nodeTree {n : ℕ} : Option (Outcome n × List Bool) → T
  | none => .nil
  | some (a,t) => .pair (.pair (outcomeTree a) (.bits t)) .nil

def nodeInput (n z T : ℕ) (w : List Bool) : BitXCode.T :=
  .pair (num n) (.pair (num z) (.pair (num T) (.bits w)))

def finishSkipped : T := .branch .arg (.literal .nil)
  (.mk (.mk (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) (.literal .nil))

def finishCurves : T :=
  let held := T.fst (.fst .arg)
  let tag := T.branch held (.literal (.pair (.tag 4) (.pair .nil .nil)))
    (.mk (.literal (.tag 2)) (.mk (.fst held) (.literal .nil)))
  .branch .arg (.literal .nil) (.mk (.mk tag (.snd (.fst .arg))) (.literal .nil))

noncomputable def nodeAfter : T :=
  let source := T.fst .outer
  let count := T.fst (.snd (.snd source))
  let tape := T.snd (.snd (.snd source))
  let a := T.fst source
  let z := T.fst (.snd source)
  let width := T.app sizeCode a
  let ignore := T.literal (.pair (.literal .nil) .nil)
  let check := T.mk (.literal checkedTrialBody) (.mk a z)
  let scanOn := fun (f held : T) => T.app (.mk (.literal packetScanLoop) (.mk width f))
    (.mk count (.mk held tape))
  .branch (.snd (.snd (.snd (.fst .arg))))
    (.app (.lam finishSkipped) (scanOn ignore (.mk .arg (.literal .nil))))
    (.app (.lam finishCurves) (scanOn check (.literal .nil)))

noncomputable def nodeCode : T :=
  let prepare := T.app (.app (.app (.app (.app YPrograms.code.SmallFactorLiteralPrepare.prepareWith
    YPrograms.code.NativeLiteralPrimeTest.test) (.literal .nil)) (.fst .arg)) (.fst (.snd .arg))) (.literal .nil)
  .app (.lam nodeAfter) prepare

noncomputable def nodePrice (n z T : ℕ) :=
  prepareCost n z + T*packetRound n.size T (trialCap n z+1)+38*n.size+200

private theorem scan_holds {A B : Type*} (r : SmallFactorStreamedTrials.Input A) (f : A → Option B)
    (n : ℕ) (a : B) {w t : List Bool} {q : Option B}
    (read : scan r f n (some a) w = some (q,t)) : q=some a := by
  rw [← scan_agrees] at read
  unfold transform thenRead at read
  cases got : tuple r n w with
  | none =>
    rw [got] at read
    contradiction
  | some p =>
    obtain ⟨v,s⟩ := p
    simp only [got,result,ret,Option.some.injEq,Prod.mk.injEq] at read
    exact read.1.symm

private theorem skipped_counted {n : ℕ} (a : Outcome n) {d : ℕ} (w : List Bool) (ρ : T) :
    Within finishSkipped
      (.pair (packetScanTree outcomeTree (scan (tuple (digitInput n.size) 8) (fun _ => none) d (some a) w))
        (.pair finishSkipped ρ))
      (nodeTree (transform (scan (tuple (digitInput n.size) 8) (fun _ => none) d (some a))
        (fun r => r.getD a) w)) 20 := by
  unfold transform thenRead
  cases h : scan (tuple (digitInput n.size) 8) (fun _ => none) d (some a) w with
  | none => exact (Within.no Within.arg Within.literal).mono (by decide)
  | some p =>
    obtain ⟨o,t⟩ := p
    have hold := scan_holds _ _ d a h
    subst o
    exact (Within.yes Within.arg
      (Within.mk (Within.mk Within.arg.left.left.left Within.arg.left.right) Within.literal)).mono (by decide)

private theorem curves_counted {n : ℕ} (big : 1<n) (r : Option (Option (SmallFactorBranch.Divisor n) × List Bool))
    (ρ : T) :
    Within finishCurves (.pair (packetScanTree (fun d : SmallFactorBranch.Divisor n => num d.val) r)
      (.pair finishCurves ρ))
      (nodeTree (r.map (fun (hit,t) => ((hit.elim (.exhausted big) Outcome.divide),t)))) 30 := by
  cases r with
  | none => exact (Within.no Within.arg Within.literal).mono (by decide)
  | some p =>
    obtain ⟨r,t⟩ := p
    cases r with
    | none => exact (Within.yes Within.arg (Within.mk
        (Within.mk (Within.no Within.arg.left.left Within.literal) Within.arg.left.right)
        Within.literal)).mono (by decide)
    | some a => exact (Within.yes Within.arg (Within.mk
        (Within.mk (Within.yes Within.arg.left.left
          (Within.mk Within.literal (Within.mk Within.arg.left.left.left Within.literal)))
          Within.arg.left.right) Within.literal)).mono (by decide)

def preparedNode {n : ℕ} (z d : ℕ) (pos : 0<n) (s : SmallFactorPreparation.Step n) : SmallFactorStreamedTrials.Input (Outcome n) :=
  let r := tuple (digitInput n.size) 8
  let skip := fun (v : Outcome n) => transform (scan r (fun _ => none) d (some v)) (fun h => h.getD v)
  match s with
  | .one h => skip (.one h)
  | .prime h => skip (.prime h)
  | .divide h => skip (.divide h)
  | .compress h => skip (.compress h)
  | .curves big _ => transform (scan r (BitCantorBudgetedTrial.execute n z pos big) d none)
      (fun h => h.elim (.exhausted big) Outcome.divide)

private theorem transforms_map {A B : Type*} (r : SmallFactorStreamedTrials.Input A) (f : A → B) (w : List Bool) :
    transform r f w = (r w).map (fun (a,t) => (f a,t)) := by
  unfold transform thenRead
  cases r w <;> rfl

private theorem checkedTrial_call {n z : ℕ} (pos : 0<n) (big : 1<n)
    (b : Fin 8 → Fin (2^n.size)) :
    Call (.pair checkedTrialBody (.pair (num n) (num z)))
      (rawPacket (List.ofFn fun i => (b i).val))
      (packetAnswer (fun d : SmallFactorBranch.Divisor n => num d.val)
        (BitCantorBudgetedTrial.execute n z pos big b)) (trialCap n z+1) := by
  have out := trial_body_counted (z := z) pos big b
  have eq : packetAnswer (fun d : SmallFactorBranch.Divisor n => num d.val)
      (BitCantorBudgetedTrial.execute n z pos big b) =
      reportedTree (BitCantorBudgetedTrial.execute n z pos big b) := by
    cases BitCantorBudgetedTrial.execute n z pos big b <;> rfl
  rw [eq]
  exact ⟨checkedTrialBody,_,rfl,out.mono (Nat.le_succ _)⟩

private theorem ignored_call {n : ℕ} (b : Fin 8 → Fin (2^n.size)) :
    Call (.pair (.literal .nil) .nil)
      (rawPacket (List.ofFn fun i => (b i).val))
      (packetAnswer (fun x : Outcome n => outcomeTree x) none) 1 :=
  ⟨.literal .nil,.nil,rfl,Within.literal⟩

private theorem nodeAfter_counted {n : ℕ} (z d : ℕ) (pos : 0<n) (s : SmallFactorPreparation.Step n) (w : List Bool) (ρ : T) :
    Within nodeAfter (.pair (prepareTree s) (.pair nodeAfter (.pair (nodeInput n z d w) ρ)))
      (nodeTree (preparedNode z d pos s w)) (d*packetRound n.size d (trialCap n z+1)+38*n.size+170) := by
  let inp := T.pair (nodeInput n z d w) ρ
  let v := prepareTree s
  let env := T.pair v (.pair nodeAfter inp)
  have nv : Within (.fst (.fst .outer)) env (num n) 5 := Within.outer.left.left
  have zv : Within (.fst (.snd (.fst .outer))) env (num z) 6 := Within.outer.left.right.left
  have dv : Within (.fst (.snd (.snd (.fst .outer)))) env (num d) 7 := Within.outer.left.right.right.left
  have tape : Within (.snd (.snd (.snd (.fst .outer)))) env (.bits w) 7 := Within.outer.left.right.right.right
  have width := size_apply nv
  have arg : Within .arg env v 2 := Within.arg
  have cond := arg.fst.snd.snd.snd
  have skip {a : Outcome n} (eq : v = outcomeTree a) (h : v.left.right.right.right = .nil) :
      Within nodeAfter env
        (nodeTree (transform (scan (tuple (digitInput n.size) 8) (fun _ => none) d (some a))
          (fun r => r.getD a) w)) (d*packetRound n.size d (trialCap n z+1)+38*n.size+170) := by
    have arg' := arg
    have cond' := cond
    rw [eq] at arg'
    rw [h] at cond'
    have inline := Within.mk (Within.literal (y := packetScanLoop))
      (Within.mk width (Within.literal (y := .pair (.literal .nil) .nil)))
    have init := Within.mk dv (Within.mk (Within.mk arg' (Within.literal (y := .nil))) tape)
    have trials := packet_scan_counted outcomeTree n.size (fun _ => none)
      (.pair (.literal .nil) .nil) ignored_call d (some a) w
    have le : d*packetRound n.size d 1 ≤ d*packetRound n.size d (trialCap n z+1) := by
      apply Nat.mul_le_mul_left
      unfold packetRound
      omega
    exact (Within.no cond' (Within.app Within.lam (Within.app inline init trials) (skipped_counted a w env))).mono (by omega)
  change Within nodeAfter env _ _
  cases s with
  | one h => exact skip rfl rfl
  | prime h => exact skip rfl rfl
  | divide h => exact skip rfl rfl
  | compress h => exact skip rfl rfl
  | curves big notPrime =>
    have h : v.left.right.right.right = .pair .nil .nil := rfl
    rw [h] at cond
    have trial := Within.mk (Within.literal (y := checkedTrialBody)) (Within.mk nv zv)
    have inline := Within.mk (Within.literal (y := packetScanLoop)) (Within.mk width trial)
    have init := Within.mk dv (Within.mk (Within.literal (y := .nil)) tape)
    have trials := packet_scan_counted (fun x : SmallFactorBranch.Divisor n => num x.val) n.size
      (BitCantorBudgetedTrial.execute n z pos big) (.pair checkedTrialBody (.pair (num n) (num z)))
      (checkedTrial_call pos big) d none w
    have done := curves_counted big (scan (tuple (digitInput n.size) 8) (BitCantorBudgetedTrial.execute n z pos big) d none w) env
    unfold preparedNode
    dsimp only
    rw [transforms_map]
    exact (Within.yes cond (Within.app Within.lam (Within.app inline init trials) done)).mono (by omega)

theorem node_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {n : ℕ} (y L : ℕ) (pos : 0<n) (w : List Bool) (ρ : T) :
    let z := cutoff y
    let d := SmallPart.trials (cutoffBits y) L
    Within nodeCode (.pair (nodeInput n z d w) ρ)
      (nodeTree (BitScreenArithmeticGenusPrefix.node rh grh BitCantorBudgetedTrial.execute n y L pos w))
      (nodePrice n z d) := by
  dsimp only
  let z := cutoff y
  let d := SmallPart.trials (cutoffBits y) L
  let env := T.pair (nodeInput n z d w) ρ
  have nv : Within (.fst .arg) env (num n) 3 := Within.arg.left
  have zv : Within (.fst (.snd .arg)) env (num z) 4 := Within.arg.right.left
  have prepare := prepare_counted rh grh pos nv zv
  let s := SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) n z pos
  have next := nodeAfter_counted z d pos s w ρ
  have agreed : preparedNode z d pos s = BitScreenArithmeticGenusPrefix.node rh grh BitCantorBudgetedTrial.execute n y L pos := by
    unfold BitScreenArithmeticGenusPrefix.node
    change _ = (match s with
      | .one h => SmallFactorStreamedWalk.skip n y L (Outcome.one h)
      | .prime h => SmallFactorStreamedWalk.skip n y L (Outcome.prime h)
      | .divide h => SmallFactorStreamedWalk.skip n y L (Outcome.divide h)
      | .compress h => SmallFactorStreamedWalk.skip n y L (Outcome.compress h)
      | .curves big _ =>
        transform (scan (tuple (digitInput n.size) 8) (BitCantorBudgetedTrial.execute n z pos big) d none)
          (fun r => match r with | some f => Outcome.divide f | none => Outcome.exhausted big))
    cases s <;> try rfl
    case curves big notPrime =>
      simp only [preparedNode]
      congr 1
      funext r
      cases r <;> rfl
  rw [agreed] at next
  refine (Within.app Within.lam prepare next).mono ?_
  change _ ≤ nodePrice n z d
  unfold nodePrice
  omega

end BitYPre
