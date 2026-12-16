module

public import BitYPrivateEllipticTrial

@[expose] public section

/-! Schedule the reached trials with a binary countdown. A hit returns
on the trial's unread suffix, and shortage remains an outer failure. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open GuardedEllipticStages (upper)
open SmallFactorStreamedTrials (Input transform thenRead ret)
open BitScreenArithmeticCursor (firstInput first_outcome trialInput scheduledInput tripleInput)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def divisorTape {n : ℕ} : Option (Option (SmallFactorBranch.Divisor n) × List Bool) → T :=
  packetScanTree (fun d : SmallFactorBranch.Divisor n => num d.val)

noncomputable def ellipticTrialNext : T :=
  let config := T.snd (.snd (.snd .outer))
  let r := T.fst .arg
  let digit := T.fst (.fst r)
  let suffix := T.snd r
  let done := T.app (.mk (.literal deterministicTrial) config) digit
  digitGuard (walkPack done suffix)

noncomputable def ellipticTrial : T :=
  .app (.lam ellipticTrialNext) (.app (.mk (.literal tripleCode) (.fst .outer)) .arg)

def trialFullParams (n y width s : ℕ) (fn : T) : T :=
  .pair (tripleConfig n n.size s) (trialParams n width (upper y) fn)

noncomputable def oneTrialPrice (n y width s fee : ℕ) : ℕ :=
  3*(s*drawRound n n.size s)+trialPrice n width (upper y) fee+350

section Trial
variable {n : ℕ} [NeZero n]

private theorem trial_after_counted (big : 1<n) (test : ℕ → Bool) {fn : T} {fee : ℕ}
    (y width s : ℕ) (tests : ∀ r≤width+1, Call fn (num r) (.bit (test r)) fee)
    (w : List Bool) (z : Option (Option (FastEllipticBits.Triple n) × List Bool)) :
    Within ellipticTrialNext (.pair (tripleTape z)
      (.pair ellipticTrialNext (.pair (.bits w) (.pair ellipticTrial (trialFullParams n y width s fn)))))
      (divisorTape (z.map fun (v,t) => (ReachedFastTrialDraft.trialResult test y width v,t)))
      (trialPrice n width (upper y) fee+40) := by
  cases z with
  | none => exact (Within.no Within.arg Within.literal).mono (by omega)
  | some p =>
    obtain ⟨out,t⟩ := p
    let env := T.pair (tripleTape (some (out,t)))
      (.pair ellipticTrialNext (.pair (.bits w) (.pair ellipticTrial (trialFullParams n y width s fn))))
    have arg : Within .arg env (tripleTape (some (out,t))) 2 := Within.arg
    have value : Within (.fst (.fst .arg)) env (packetAnswer tripleVal out) 4 := arg.left.left
    have suffix : Within (.snd (.fst .arg)) env (.bits t) 4 := arg.left.right
    change Within ellipticTrialNext env _ _
    cases out with
    | none =>
      refine (Within.yes arg (Within.no value (walkPack_counted (Within.literal (y := .nil)) suffix))).mono ?_
      omega
    | some z =>
      have config : Within (.snd (.snd (.snd .outer))) env (trialParams n width (upper y) fn) 6 :=
        Within.outer.right.right.right
      let q : CurveInput := ⟨n,big,z⟩
      have raw := deterministic_trial_counted q y width test tests
      have out := Within.app (Within.mk (Within.literal (y := deterministicTrial)) config) value.left raw
      have eq : reportedTree (ReachedFastTrialDraft.trialResult test y width (some z)) =
          packetAnswer (fun d : SmallFactorBranch.Divisor n => num d.val) (ReachedFastTrialDraft.trialResult test y width (some z)) := by
        cases ReachedFastTrialDraft.trialResult test y width (some z) <;> rfl
      change Within _ _ (reportedTree (ReachedFastTrialDraft.trialResult test y width (some z))) _ at out
      rw [eq] at out
      refine (Within.yes arg (Within.yes value (walkPack_counted out suffix))).mono ?_
      change _ ≤ trialPrice q.n width (upper y) fee+40
      omega

theorem elliptic_trial_call (big : 1<n) (test : ℕ → Bool) {fn : T} {fee : ℕ}
    (y width s : ℕ) (tests : ∀ r≤width+1, Call fn (num r) (.bit (test r)) fee) (w : List Bool) :
    Call (.pair ellipticTrial (trialFullParams n y width s fn)) (.bits w)
      (divisorTape (trialInput n test y width s w)) (oneTrialPrice n y width s fee) := by
  let env := T.pair (.bits w) (.pair ellipticTrial (trialFullParams n y width s fn))
  have args : Within (.fst .outer) env (tripleConfig n n.size s) 4 := Within.outer.left
  have tape : Within .arg env (.bits w) 2 := Within.arg
  have triple := Within.app (Within.mk (Within.literal (y := tripleCode)) args) tape (triple_counted n n.size s w)
  have out := trial_after_counted big test y width s tests w (tripleInput n n.size s w)
  refine ⟨ellipticTrial,_,rfl,?_⟩
  have h : trialInput n test y width s w =
      (tripleInput n n.size s w).map (fun (v,t) => (ReachedFastTrialDraft.trialResult test y width v,t)) := by
    unfold trialInput transform thenRead
    cases tripleInput n n.size s w <;> rfl
  rw [h]
  refine (Within.app Within.lam triple out).mono ?_
  unfold oneTrialPrice
  omega

end Trial

def trialLoopNext : T :=
  let old := T.fst .outer
  let h := T.fst old
  let a := T.fst (.fst .arg)
  let t := T.snd (.fst .arg)
  .branch .arg (.literal .nil) (.branch a
    (.app (.snd .outer) (.mk (.app predCode h) t)) .arg)

def trialLoop : T :=
  let h := T.fst .arg
  let w := T.snd .arg
  .branch h (walkPack (.literal .nil) w) (.app (.lam trialLoopNext) (.app .outer w))

def trialsCharge (h fee : ℕ) := h*(fee+15*h.size+70)+15

theorem trial_loop_counted {n : ℕ} (p : Input (Option (SmallFactorBranch.Divisor n))) {fn : T} {fee : ℕ}
    (run : ∀ w, Call fn (.bits w) (divisorTape (p w)) fee) (h : ℕ) (w : List Bool) :
    Within trialLoop (.pair (.pair (num h) (.bits w)) (.pair trialLoop fn))
      (divisorTape (firstInput p h w)) (trialsCharge h fee) := by
  induction h generalizing w with
  | zero =>
    let env := T.pair (.pair (num 0) (.bits w)) (.pair trialLoop fn)
    have c : Within (.fst .arg) env .nil 3 := num_zero ▸ Within.arg.left
    have tape : Within (.snd .arg) env (.bits w) 3 := Within.arg.right
    exact (Within.no c (walkPack_counted (Within.literal (y := .nil)) tape)).mono (by simp [trialsCharge])
  | succ h ih =>
    let env := T.pair (.pair (num (h+1)) (.bits w)) (.pair trialLoop fn)
    have c : Within (.fst .arg) env (num (h+1)) 3 := Within.arg.left
    have tape : Within (.snd .arg) env (.bits w) 3 := Within.arg.right
    have read := (run w).run (Within.outer : Within .outer env fn 3) tape
    have inc : h*(fee+15*h.size+70)≤h*(fee+15*(h+1).size+70) := by
      have width := Nat.size_le_size (Nat.le_succ h)
      gcongr
    rw [first_outcome]
    cases hit : p w with
    | none =>
      rw [hit] at read
      refine (Within.positive c (Nat.succ_pos h)
        (Within.app Within.lam read (Within.no Within.arg Within.literal))).mono ?_
      unfold trialsCharge
      rw [Nat.add_mul,Nat.one_mul]
      omega
    | some pair =>
      obtain ⟨out,t⟩ := pair
      rw [hit] at read
      let next := T.pair (divisorTape (some (out,t))) (.pair trialLoopNext env)
      have arg : Within .arg next (divisorTape (some (out,t))) 2 := Within.arg
      have a : Within (.fst (.fst .arg)) next (packetAnswer (fun d : SmallFactorBranch.Divisor n => num d.val) out) 4 :=
        arg.left.left
      cases out with
      | some d =>
        refine (Within.positive c (Nat.succ_pos h) (Within.app Within.lam read
          (Within.yes arg (Within.yes a arg)))).mono ?_
        unfold trialsCharge
        rw [Nat.add_mul,Nat.one_mul]
        omega
      | none =>
        have hRep : Within (.fst (.fst .outer)) next (num (h+1)) 5 := Within.outer.left.left
        have prev := pred_visit hRep
        rw [Nat.add_sub_cancel] at prev
        have self : Within (.snd .outer) next (.pair trialLoop fn) 4 := Within.outer.right
        have body := Within.app self (Within.mk prev arg.left.right) (ih t)
        refine (Within.positive c (Nat.succ_pos h) (Within.app Within.lam read
          (Within.yes arg (Within.no a body)))).mono ?_
        unfold trialsCharge
        rw [Nat.add_mul,Nat.one_mul]
        omega

end BitYPrivate
