module

public import BitYPreSetup
public import BitYPrePacket
public import BitYPreReport
public import BitYPreGenusScan
public import BitYUniform

@[expose] public section

/-! Run one genus packet with the same checked range, setup, stage
sequence and divisor validation as the budgeted trial. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic
open GenusTwoCompositeDraw (Bits fromBits inRange)
open BitCantorDenseSetup (setup Prepared)
open BitCantorStageCursor (scan scan_from_zero)

set_option maxRecDepth 12000
set_option linter.style.haveILetI false

def checkedStages {n : ℕ} (z : ℕ) (p : Prepared n) : Result (BitCantorDenseStep.Pair n) :=
  scan p.f (z+1) 0 ⟨p.u,p.v⟩

noncomputable def trialScan : T := scanLoop (stageAdvanceCode curveAddCode)

noncomputable def trialDone : T :=
  let cap := T.snd (.snd .outer)
  let n := T.fst cap
  let z := T.snd cap
  let p := T.fst (.snd .arg)
  let fn := T.mk (.literal trialScan) (.mk n (.fst p))
  let set := T.mk (.app succCode z) (.mk (.literal (num 0)) (.snd p))
  let report := T.mk (.literal reportBody) n
  .branch (.fst .arg) (.app report (.app fn set)) (.app report .arg)

noncomputable def checkedTrialBody : T :=
  let n := T.fst .outer
  .branch (.app (.mk (.literal packetCheck) n) .arg) (.literal .nil)
    (.app (.lam trialDone) (.app (.lam (BitYSeed.body setup_fast)) (.mk n .arg)))

noncomputable def trialCap (n z : ℕ) : ℕ :=
  (n.size+2)^BitYSeed.exp setup_fast+(z+1)*scanRound (genusStageFee n (z+1)) (z+1)+
    reportCost n+15*z.size+305*n.size+900

noncomputable def trialEnv (n z : ℕ) (packet : T) : T :=
  .pair packet (.pair checkedTrialBody (.pair (num n) (num z)))

open Classical in
theorem checked_trial_value {n z : ℕ} (pos : 0<n) (big : 1<n) (b : Bits n) :
    BitCantorBudgetedTrial.execute n z pos big b =
      if inRange b then BitCantorDenseTrial.reported n ((setup (fromBits b)).bind (checkedStages z)) else none := by
  letI : NeZero n := ⟨pos.ne'⟩
  letI : Fact (1<n) := ⟨big⟩
  unfold BitCantorBudgetedTrial.execute
  rw [BitCantorBudgetedTrial.tick_eq z _ b le_rfl]
  simp only [Option.getD_some,BitCantorDenseTrial.trial,BitCantorDenseTrial.run]
  by_cases fits : inRange b
  · simp only [ite_eq_left fits]
    congr 1
    apply congrArg ((setup (fromBits b)).bind)
    exact funext (fun a => (scan_from_zero a.f z ⟨a.u,a.v⟩).symm)
  · simp only [ite_eq_right fits]

private theorem canonical_result {A : Type*} {enc : A → T} (p : Result A) :
    RResult (fun a x => x=enc a) p (resultTree enc p) := by
  cases p with
  | ok _ => exact ⟨rfl,rfl,trivial⟩
  | factor _ => exact ⟨rfl,rfl,trivial⟩
  | invalid => exact ⟨rfl,trivial⟩

noncomputable def trialDonePrice (n z : ℕ) : ℕ :=
  (z+1)*scanRound (genusStageFee n (z+1)) (z+1)+reportCost n+15*z.size+200

theorem trial_done_counted {n z : ℕ} (big : 1<n) (x : GenusTwoCompositeDraw.Tape n) (packet : T) :
    Within trialDone (.pair (resultTree preparedTree (setup x)) (.pair trialDone (trialEnv n z packet)))
      (reportedTree (BitCantorDenseTrial.reported n ((setup x).bind (checkedStages z)))) (trialDonePrice n z) := by
  let old := trialEnv n z packet
  let cap := T.snd (.snd .outer)
  let v := resultTree preparedTree (setup x)
  let env := T.pair v (.pair trialDone old)
  have nRep : Within (.fst cap) env (num n) 6 := Within.outer.right.right.left
  have zRep : Within (.snd cap) env (num z) 6 := Within.outer.right.right.right
  have report := Within.mk (Within.literal (y := reportBody)) nRep
  have tag : Within (.fst .arg) env v.left 3 := Within.arg.fst
  have arg : Within .arg env v 2 := Within.arg
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1<n) := ⟨big⟩
  change Within trialDone env _ _
  cases checked : setup x with
  | invalid =>
    have t : v.left = .tag 2 := by simp [v,checked,resultTree,T.left]
    rw [t] at tag
    have finish := report_counted (canonical_result (enc := preparedTree) (setup x)) (n := n)
    have eq : reportedTree (BitCantorDenseTrial.reported n (setup x)) = reportedTree (n := n) none := by rw [checked]; rfl
    rw [eq] at finish
    refine (Within.yes tag (Within.app report arg finish)).mono ?_
    unfold trialDonePrice
    omega
  | factor d =>
    have t : v.left = .tag 1 := by simp [v,checked,resultTree,T.left]
    rw [t] at tag
    have finish := report_counted (canonical_result (enc := preparedTree) (setup x)) (n := n)
    have eq : reportedTree (BitCantorDenseTrial.reported n (setup x)) =
        reportedTree (BitCantorDenseTrial.reported n (.factor d : Result (Prepared n))) := by rw [checked]
    rw [eq] at finish
    refine (Within.yes tag (Within.app report arg finish)).mono ?_
    unfold trialDonePrice
    omega
  | ok a =>
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    letI : Fact p.Prime := ⟨hp⟩
    let pt : BitCantorDenseStep.Pair n := ⟨a.u,a.v⟩
    obtain ⟨fSize,monic,degree,g⟩ := setup_small div checked
    have representation := point_tree_repr pt
    obtain ⟨y,scan,spec⟩ := genus_scan_counted div (dense_repr a.f) representation fSize monic degree g
      (show 0+(z+1)≤z+1 by omega)
    have t : v.left=.nil := by simp [v,checked,resultTree,T.tag,T.left]
    rw [t] at tag
    have leaves : v.right.left=preparedTree a := by simp [v,checked,resultTree,T.right,T.left]
    have prep : Within (.fst (.snd .arg)) env (preparedTree a) 4 := leaves ▸ arg.snd.fst
    have fᵣ : Within (.fst (.fst (.snd .arg))) env (denseTree a.f) 5 := prep.left
    have pᵣ : Within (.snd (.fst (.snd .arg))) env (pointTree pt) 5 := prep.right
    have crc := Within.mk (Within.literal (y := trialScan)) (Within.mk nRep fᵣ)
    have state := Within.mk (succ_apply zRep) (Within.mk (Within.literal (y := num 0)) pᵣ)
    have work := Within.app crc state scan
    refine (Within.no tag (Within.app report work (report_counted spec))).mono ?_
    unfold trialDonePrice
    omega

theorem trial_body_counted {n z : ℕ} (pos : 0<n) (big : 1<n) (b : Bits n) :
    Within checkedTrialBody (trialEnv n z (rawPacket (packetValues b)))
      (reportedTree (BitCantorBudgetedTrial.execute n z pos big b)) (trialCap n z) := by
  let env := trialEnv n z (rawPacket (packetValues b))
  have nRep : Within (.fst .outer) env (num n) 4 := Within.outer.left
  have arg : Within .arg env (rawPacket (packetValues b)) 2 := Within.arg
  have check := Within.app (Within.mk (Within.literal (y := packetCheck)) nRep) arg
    (packet_check_body n (packetValues b))
  have len : (packetValues b).length=8 := List.length_ofFn
  rw [len] at check
  rw [checked_trial_value]
  by_cases fits : inRange b
  · rw [ite_eq_left fits]
    rw [(packet_fits b).mpr fits] at check
    let t : TapeInput := ⟨n,big,fromBits b⟩
    have raw : Within .arg env (denseTree (List.ofFn t.x)) 2 := (packet_as_residues pos fits) ▸ arg
    have entry : Within (.mk (.fst .outer) .arg) env t.tree 7 := Within.mk nRep raw
    have setupRun := Within.app Within.lam entry (BitYSeed.priced setup_fast t _)
    have tw : t.width = n.size := rfl
    rw [tw] at setupRun
    have done := trial_done_counted (z := z) big (fromBits b) (rawPacket (packetValues b))
    refine (Within.yes check (Within.app Within.lam setupRun done)).mono ?_
    unfold trialCap trialDonePrice
    omega
  · rw [ite_eq_right fits]
    have bad : residuesIn n (packetValues b)=false :=
      Bool.eq_false_of_not_eq_true (fun h => fits ((packet_fits b).mp h))
    rw [bad] at check
    refine (Within.no check Within.literal).mono ?_
    unfold trialCap
    omega

end BitYPre
