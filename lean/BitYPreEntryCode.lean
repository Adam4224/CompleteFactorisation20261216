module

public import BitYPreWalkCost
public import BitYPreSchedule
public import BitYLinkPre

@[expose] public section

/-! A counted preliminary phase on the same input and receipt as the
joined execution. A perfect-power hit returns before reading any bits. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost
open SmallFactorStreamedTrials (ret thenRead transform)
open BitCantorPaidTreeBound (potential)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

open Classical in
def checkHead (n : ℕ) : Option ℕ → Option (SmallFactorBranch.Divisor n)
  | none => none
  | some d => if h : GuardedCantorArithmetic.proper n d then some ⟨d,h⟩ else none

theorem check_head_eq (n y : ℕ) {a : ℕ} (t : SmallPart.Tree a) :
    checkHead n (firstTreePrime y t) = PrintedSmallFactorPreliminary.firstDivisor n (SmallPart.extract y t).1 := by
  rw [← first_tree_eq]
  cases (SmallPart.extract y t).1 with
  | nil => rfl
  | cons p ps =>
    simp only [List.head?_cons, Option.map_some, checkHead,
      PrintedSmallFactorPreliminary.firstDivisor, GuardedCantorArithmetic.proper]
    let P := 1 < p.1 ∧ p.1 < n ∧ p.1 ∣ n
    exact congrArg (fun d : Decidable P =>
      @dite (Option (SmallFactorBranch.Divisor n)) P d (fun h => some ⟨p.1,h⟩) (fun _ => none))
      (Subsingleton.elim (Classical.propDecidable P) (inferInstanceAs (Decidable (1 < p.1 ∧ p.1 < n ∧ p.1 ∣ n))))

def preFinish : T :=
  let a := T.fst (.fst .arg)
  let w := T.snd (.fst .arg)
  let report := T.mk (.literal reportBody) .outer
  let factor := T.mk (.literal (.tag 1)) (.mk (.fst a) (.literal .nil))
  .branch .arg (.literal .nil)
    (.branch a (walkPack (.literal .nil) w) (walkPack (.app report factor) w))

noncomputable def preWalk : T :=
  let source := T.fst (.snd (.snd .outer))
  let n := T.fst source
  let w := T.snd (.snd source)
  let walk := T.app (.mk (.literal walkCode) .arg) (.mk n (.mk n w))
  .app (.mk (.literal preFinish) n) walk

noncomputable def preChoose : T :=
  let source := T.fst .outer
  let n := T.fst source
  let w := T.snd (.snd source)
  let powerBase := T.fst (.fst .arg)
  .branch .arg (.app (.lam preWalk) (.app (.lam (BitYSeed.body pre_schedule_fast)) n))
    (walkPack (.mk powerBase (.literal .nil)) w)

noncomputable def preliminaryCode : T :=
  .app (.lam preChoose) (.app YPrograms.code.SmallFactorPreparation.power (.fst .arg))

theorem finish_pre_counted (N : ℕ) (r : Option (Option ℕ × List Bool)) :
    Within preFinish (.pair (firstTape r) (.pair preFinish (num N)))
      (BitYPhase.receipt (r.map (fun (o,w) => (checkHead N o,w)))) (reportCost N+40) := by
  cases r with
  | none => exact (Within.no Within.arg Within.literal).mono (by omega)
  | some p =>
    obtain ⟨o,w⟩ := p
    let env := T.pair (firstTape (some (o,w))) (.pair preFinish (num N))
    have arg : Within .arg env (firstTape (some (o,w))) 2 := Within.arg
    have a : Within (.fst (.fst .arg)) env (packetAnswer num o) 4 := arg.left.left
    have tape : Within (.snd (.fst .arg)) env (.bits w) 4 := arg.left.right
    change Within preFinish env _ _
    cases o with
    | none =>
      refine (Within.yes arg (Within.no a (walkPack_counted (Within.literal (y := .nil)) tape))).mono ?_
      omega
    | some d =>
      let v := T.pair (.tag 1) (.pair (num d) .nil)
      have spec : RResult (fun (_ : Unit) (_ : T) => True) (.factor d) v := ⟨rfl,rfl,trivial⟩
      have value := report_counted (n := N) spec
      have valueEq : BitCantorDenseTrial.reported N (.factor d : GuardedCantorArithmetic.Result Unit) = checkHead N (some d) := by
        by_cases h : GuardedCantorArithmetic.proper N d
        · simp only [BitCantorDenseTrial.reported,checkHead,dite_eq_left h]
        · simp only [BitCantorDenseTrial.reported,checkHead,dite_eq_right h]
      rw [valueEq] at value
      have modN : Within .outer env (num N) 3 := Within.outer
      have f := Within.mk (Within.literal (y := reportBody)) modN
      have data := Within.mk (Within.literal (y := .tag 1)) (Within.mk a.left (Within.literal (y := .nil)))
      have out := Within.app f data value
      refine (Within.yes arg (Within.yes a (walkPack_counted out tape))).mono ?_
      omega

theorem pre_run_via_first (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {N : ℕ} (pos : 0<N) (w : List Bool) (noPower : SmallFactorPreparation.power N=none) :
    BitDirectJoinedPaidAttempt.pre rh grh N pos w =
      (firstRun rh grh BitCantorBudgetedTrial.execute (BitDirectJoinedPaidAttempt.cutoff N) N.size N N pos w).map
        (fun (o,t) => (checkHead N o,t)) := by
  rw [BitDirectJoinedPaidAttempt.pre,noPower]
  rw [firstRun_agrees]
  dsimp only
  unfold transform thenRead
  cases BitScreenArithmeticGenusPrefix.run rh grh BitCantorBudgetedTrial.execute
    (BitDirectJoinedPaidAttempt.cutoff N) N.size N N pos w with
  | none => rfl
  | some r =>
    obtain ⟨t,rest⟩ := r
    simp only [ret,Option.map_some]
    rw [check_head_eq]

theorem preliminary_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {F N : ℕ} (pos : 0<N) (k : ℕ) (w : List Bool)
    (cost : ∀ b≤N, nodePrice b (GuardedCantorRecognition.cutoff (BitDirectJoinedPaidAttempt.cutoff N))
      (SmallPart.trials (GuardedCantorRecognition.cutoffBits (BitDirectJoinedPaidAttempt.cutoff N)) N.size) +
      walkWork b N + 300 ≤ F) :
    Within preliminaryCode (BitYPhase.root preliminaryCode N k w)
      (BitYPhase.receipt (BitDirectJoinedPaidAttempt.pre rh grh N pos w))
      (potential N*F+(N.size+2)^BitYSeed.exp pre_schedule_fast+powerSearchCost N.size+reportCost N+300) := by
  let env := BitYPhase.root preliminaryCode N k w
  let y := BitDirectJoinedPaidAttempt.cutoff N
  let z := GuardedCantorRecognition.cutoff y
  let d := SmallPart.trials (GuardedCantorRecognition.cutoffBits y) N.size
  have nRep : Within (.fst .arg) env (num N) 3 := Within.arg.left
  have pow : Within (.app YPrograms.code.SmallFactorPreparation.power (.fst .arg)) env
      (optionTree ((SmallFactorPreparation.power N).map powerTree)) (3+powerSearchCost N.size) := by
    simpa only [powerSearchCost,Nat.add_assoc] using first_power_counted nRep
  cases power : SmallFactorPreparation.power N with
  | some p =>
    rw [power] at pow
    rw [BitDirectJoinedPaidAttempt.pre,power]
    let choose := T.pair (optionTree (.some (powerTree p))) (.pair preChoose env)
    have hit : Within .arg choose (.pair (powerTree p) .nil) 2 := Within.arg
    have wRep : Within (.snd (.snd (.fst .outer))) choose (.bits w) 6 := Within.outer.left.right.right
    refine (Within.app Within.lam pow (Within.yes hit
      (walkPack_counted (Within.mk hit.left.left (Within.literal (y := .nil))) wRep))).mono ?_
    omega
  | none =>
    rw [power] at pow
    rw [pre_run_via_first rh grh pos w power]
    let choose := T.pair .nil (.pair preChoose env)
    let walk := T.pair (walkShared y z d) (.pair preWalk choose)
    have chosenN : Within (.fst (.fst .outer)) choose (num N) 5 := Within.outer.left.left
    let scheduleBody := BitYSeed.body pre_schedule_fast
    have schedule := Within.app Within.lam chosenN (BitYSeed.priced pre_schedule_fast N (.pair scheduleBody choose))
    have sourceN : Within (.fst (.fst (.snd (.snd .outer)))) walk (num N) 7 := Within.outer.right.right.left.left
    have sourceW : Within (.snd (.snd (.fst (.snd (.snd .outer))))) walk (.bits w) 8 :=
      Within.outer.right.right.left.right.right
    have metadata : Within .arg walk (walkShared y z d) 2 := Within.arg
    have visited := walk_counted rh grh y N.size cost N N le_rfl le_rfl pos w
    have walked := Within.app (Within.mk (Within.literal (y := walkCode)) metadata)
      (Within.mk sourceN (Within.mk sourceN sourceW)) visited
    have finish := Within.app (Within.mk (Within.literal (y := preFinish)) sourceN) walked
      (finish_pre_counted N (firstRun rh grh BitCantorBudgetedTrial.execute y N.size N N pos w))
    refine (Within.app Within.lam pow (Within.no Within.arg (Within.app Within.lam schedule finish))).mono ?_
    omega

end BitYPre
