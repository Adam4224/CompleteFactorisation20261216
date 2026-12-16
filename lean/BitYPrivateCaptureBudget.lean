module

public import BitYPrivateCaptureControl
public import BitYPreScan

@[expose] public section

/-! Lift a reserve-conserving slot receipt to the reached private
controller. Terminal slots pay their full receipt before returning. -/
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open PrivateChronological (Row)
open PrivateCanonicalProduct (PairCode)
open PrivateWordProduct (Records)
open MainPrivateScreenScan (Counts)
open FairCursorLaw (Cursor)
open KalaiClassLaw (Reduced)

set_option maxRecDepth 13000
set_option maxHeartbeats 3000000

abbrev controlEnv (counts : Counts → T) (slot : T) (cap h b : ℕ) (used : Counts) (w : List Bool) :=
  T.pair (controllerInput counts h b used w) (.pair controller (.pair slot (num cap)))

private theorem controller_stop {N : ℕ} (rows : Records → T) (counts : Counts → T) (ρ : T)
    (r : CaptureReply N) :
    Within controllerAfter (.pair (captureStepTree rows counts (.stop r)) (.pair controllerAfter ρ))
      (captureTape rows r) 8 :=
  (Within.no Within.arg.left Within.arg.right).mono (by decide)

private theorem controller_next {N : ℕ} (rows : Records → T) (counts : Counts → T) (slot : T)
    (cap h b : ℕ) (c : Counts) (w : List Bool) (row : Row N) (keep : Option Records)
    (d : Counts) (tail : List Bool) (r : CaptureReply N) {i : ℕ}
    (child : Within controller (controlEnv counts slot cap h (b+1) d tail) (captureTape rows r) i) :
    Within controllerAfter (.pair (captureStepTree rows counts (.next row keep d tail))
      (.pair controllerAfter (controlEnv counts slot cap (h+1) b c w)))
      (captureTape rows (prependReply b keep row r)) (i+15*(h+1).size+15*b.size+290) := by
  let env := T.pair (captureStepTree rows counts (.next row keep d tail))
    (.pair controllerAfter (controlEnv counts slot cap (h+1) b c w))
  have a : Within .arg env (captureStepTree rows counts (.next row keep d tail)) 2 := Within.arg
  have fuel : Within (.fst (.fst .outer)) env (num (h+1)) 5 := Within.outer.left.left
  have idx : Within (.fst (.snd (.fst .outer))) env (num b) 6 := Within.outer.left.right.left
  have rowRep : Within (.fst (.snd .arg)) env (rowTree row) 4 := a.right.left
  have keepRep : Within (.fst (.snd (.snd .arg))) env (retainedTree rows keep) 5 := a.right.right.left
  have nextRep : Within (.fst (.snd (.snd (.snd .arg)))) env (counts d) 6 := a.right.right.right.left
  have tape : Within (.snd (.snd (.snd (.snd .arg)))) env (.bits tail) 6 := a.right.right.right.right
  have fn : Within (.snd .outer) env (.pair controller (.pair slot (num cap))) 4 := Within.outer.right
  have prev := pred_visit fuel
  rw [Nat.add_sub_cancel] at prev
  have rest := Within.app fn (Within.mk prev (Within.mk (succ_apply idx) (Within.mk nextRep tape))) child
  have wrap := Within.mk (Within.literal (y := prependBody)) (Within.mk idx (Within.mk rowRep keepRep))
  refine (Within.yes a.left (Within.app wrap rest (prepend_counted rows b keep row r))).mono ?_
  omega

def controlCharge (cap W ordinary : ℕ) := ordinary+38*cap.size+30*W+500

theorem controller_counted {N : ℕ} (rows : Records → T) (counts : Counts → T) (slot : T)
    (cap W ordinary : ℕ) {next : CaptureSlot N} {cost : ℕ → Counts → List Bool → ℕ}
    {valid : Counts → Prop} {reserve : Counts → ℕ}
    (quota : CaptureQuota next cost valid reserve)
    (encode : ∀ c, (counts c).right.right.left=num c.rows)
    (slotRun : ∀ b c w, valid c → Call slot (controllerSlotInput counts b c w)
      (captureStepTree rows counts (next b c w)) (ordinary+cost b c w))
    (h b : ℕ) (width : (b+h).size≤W) (used : Counts) (ok : valid used) (w : List Bool) :
    Within controller (controlEnv counts slot cap h b used w)
      (captureTape rows (captureWalk cap next h b used w)) ((h+1)*controlCharge cap W ordinary+reserve used) := by
  induction h generalizing b used w with
  | zero =>
    let env := controlEnv counts slot cap 0 b used w
    have c : Within (.snd .outer) env (num cap) 4 := Within.outer.right
    have countRep : Within (.fst (.snd (.snd .arg))) env (counts used) 5 := Within.arg.right.right.left
    have usedRep := countRep.snd.snd.fst
    rw [encode] at usedRep
    have test := le_apply c usedRep
    have fit := min_le_left cap.size used.rows.size
    have tape : Within (.snd (.snd (.snd .arg))) env (.bits w) 5 := Within.arg.right.right.right
    have fuel : Within (.fst .arg) env .nil 3 := num_zero ▸ Within.arg.left
    rw [captureWalk]
    by_cases rowsMet : cap≤used.rows
    · rw [ite_eq_left rowsMet]
      rw [decide_eq_true rowsMet] at test
      refine (Within.yes test (Within.mk Within.literal tape)).mono ?_
      unfold controlCharge
      omega
    · rw [ite_eq_right rowsMet]
      rw [decide_eq_false rowsMet] at test
      refine (Within.no test (Within.no fuel (Within.mk Within.literal tape))).mono ?_
      unfold controlCharge
      omega
  | succ h ih =>
    let env := controlEnv counts slot cap (h+1) b used w
    have c : Within (.snd .outer) env (num cap) 4 := Within.outer.right
    have countRep : Within (.fst (.snd (.snd .arg))) env (counts used) 5 := Within.arg.right.right.left
    have usedRep := countRep.snd.snd.fst
    rw [encode] at usedRep
    have test := le_apply c usedRep
    have fit := min_le_left cap.size used.rows.size
    have tape : Within (.snd (.snd (.snd .arg))) env (.bits w) 5 := Within.arg.right.right.right
    have fuel : Within (.fst .arg) env (num (h+1)) 3 := Within.arg.left
    have sizeH := (Nat.size_le_size (show h+1≤b+(h+1) by omega)).trans width
    have sizeB := (Nat.size_le_size (show b≤b+(h+1) by omega)).trans width
    rw [captureWalk]
    by_cases rowsMet : cap≤used.rows
    · rw [ite_eq_left rowsMet]
      rw [decide_eq_true rowsMet] at test
      refine (Within.yes test (Within.mk Within.literal tape)).mono ?_
      rw [Nat.add_mul,Nat.one_mul]
      unfold controlCharge
      omega
    · rw [ite_eq_right rowsMet]
      rw [decide_eq_false rowsMet] at test
      have closure : Within (.fst .outer) env slot 4 := Within.outer.left
      have read := (slotRun b used w ok).run closure
        (Within.arg.right : Within (.snd .arg) env (controllerSlotInput counts b used w) 3)
      cases seen : next b used w with
      | stop r =>
        rw [seen] at read
        have part := quota.stop b used w ok
        refine (Within.no test (Within.positive fuel (Nat.succ_pos h) (Within.app Within.lam read
          (controller_stop rows counts env r)))).mono ?_
        rw [Nat.add_mul,Nat.one_mul]
        unfold controlCharge
        omega
      | next row keep d tail =>
        rw [seen] at read
        obtain ⟨dOk,paid⟩ := quota.advance b used w row keep d tail ok seen
        have nextWidth : ((b+1)+h).size≤W := by rw [Nat.add_right_comm b 1 h,Nat.add_assoc]; exact width
        have child := ih (b+1) nextWidth d dOk tail
        have wrap := controller_next rows counts slot cap h b used w row keep d tail _ child
        refine (Within.no test (Within.positive fuel (Nat.succ_pos h) (Within.app Within.lam read wrap))).mono ?_
        simp only [Nat.add_mul,Nat.one_mul]
        have controlCap : 15*(h+1).size+15*b.size+290+ordinary+38*min cap.size used.rows.size+90 ≤
            controlCharge cap W ordinary := by unfold controlCharge; omega
        omega

def captureSlotCharge {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N)))
    (measure : BitPrivateScreenEpoch.Meter N) (I : PairCode) (b : ℕ) (c : Counts) (w : List Bool) : ℕ :=
  match draw w with
  | (none,_) => 0
  | (some t,rest) =>
    match PrivateChronological.step N I (.ofAccepted t) with
    | .factor _ => 0
    | .accepted row => (measure b c row.endpoint.a rest).work

theorem capture_quota_reached {N : ℕ} [NeZero N] (draw : Cursor (Option (Reduced N)))
    (screen : BitPrivateDirectDriver.Screen N) (I : PairCode) {measure : BitPrivateScreenEpoch.Meter N}
    {valid : Counts → Prop} {reserve : Counts → ℕ}
    (law : BitPrivateScreenEpoch.Conserves measure valid reserve)
    (same : ∀ b c a w, (measure b c a w).result=screen b c a w) :
    CaptureQuota (captureSlotValue draw screen I) (captureSlotCharge draw measure I) valid reserve where
  stop b c w ok := by
    unfold captureSlotCharge
    rcases draw w with ⟨out,t⟩
    cases out with
    | none => exact Nat.zero_le _
    | some v =>
      dsimp only
      cases PrivateChronological.step N I (.ofAccepted v) with
      | factor d => exact Nat.zero_le _
      | accepted row => exact law.stop b c row.endpoint.a t ok
  advance b c w row retained d tail ok hit := by
    unfold captureSlotCharge
    rcases seen : draw w with ⟨out,t⟩
    simp only [captureSlotValue,seen] at hit
    cases out with
    | none => contradiction
    | some v =>
      dsimp only at hit ⊢
      cases got : PrivateChronological.step N I (.ofAccepted v) with
      | factor j => simp only [got] at hit; contradiction
      | accepted p =>
        try simp only [got] at hit
        cases read : screen b c p.endpoint.a t with
        | none => simp only [read] at hit; contradiction
        | some result =>
          try simp only [read] at hit
          obtain ⟨rep,endTape⟩ := result
          have reached := (same b c p.endpoint.a t).trans read
          cases rep with
          | discarded c' =>
            have next := law.advance b c p.endpoint.a t (.discarded c') endTape c' ok reached rfl
            cases hit
            exact next
          | retained c' data =>
            have next := law.advance b c p.endpoint.a t (.retained c' data) endTape c' ok reached rfl
            cases hit
            exact next
          | halted reason => contradiction

end BitYPrivate
