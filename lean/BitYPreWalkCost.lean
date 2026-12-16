module

public import BitYPreWalkCode
import all BitCantorPaidTreeBound

@[expose] public section

/-! The reached recursion charges once per entered cofactor. The cost
potential is logarithmic whether or not the tape is exhausted. -/
noncomputable section
namespace BitYPre

open BitXCode BitYCost
open SmallFactorDispatcher (Outcome divideFacts)
open SmallFactorStreamedTrials (thenRead transform ret)
open BitCantorPaidTreeBound (potential)
open private split_room power_room positive from BitCantorPaidTreeBound

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev FirstKid := (b : ℕ) → 0<b → List Bool → Option (Option ℕ × List Bool)

def walkReply (y : ℕ) (kid : FirstKid) {a : ℕ} :
    Option (Outcome a × List Bool) → Option (Option ℕ × List Bool)
  | none => none
  | some (.one _,t) | some (.exhausted _,t) => some (none,t)
  | some (.prime _,t) => some ((if a≤y then some a else none),t)
  | some (.divide d,t) =>
    let left := kid d.val (by have := d.property.1; omega) t
    left.bind (fun (v,w) => rightAnswer v (kid (a/d.val) (by have := (divideFacts d).1; omega) w))
  | some (.compress w,t) => kid w.base (by have := w.base_ge; omega) t

def walkWork (a h : ℕ) : ℕ := a.size*(159*a.size+192)+100*a.size+100*h.size+700

theorem walkPack_counted {a A t ρ : T} {w : List Bool} {i j : ℕ}
    (ha : Within A ρ a i) (ht : Within t ρ (.bits w) j) :
    Within (walkPack A t) ρ (.pair (.pair a (.bits w)) .nil) (i+j+3) :=
  (Within.mk (Within.mk ha ht) Within.literal).mono (by omega)

private theorem div_runtime {a b : ℕ} {A B ρ : T} {i j : ℕ}
    (ha : Within A ρ (num a) i) (hb : Within B ρ (num b) j) :
    Within (.app (.app divCode A) B) ρ (num (a/b)) (i+j+a.size*(159*a.size+192)+31) := by
  obtain ⟨p,ip,ha⟩ := ha
  obtain ⟨q,jq,hb⟩ := hb
  obtain ⟨n,le,run⟩ := BitYArithmetic.div_counted ha hb
  have fit : BitYArithmetic.divCost a b≤a.size*(159*a.size+192) := by
    unfold BitYArithmetic.divCost
    gcongr
    exact min_le_left _ _
  exact ⟨n,by omega,run⟩

theorem walk_after_counted {h a y z d F : ℕ} {ρ : T} {kid : FirstKid}
    (calls : ∀ b (pos : 0<b), b<a → ∀ t,
      Call (.pair ρ (walkShared y z d)) (walkState h b t) (firstTape (kid b pos t)) (potential b*F))
    (w : List Bool) (r : Option (Outcome a × List Bool)) :
    Within walkAfter (.pair (nodeTree r) (.pair walkAfter
      (.pair (walkState (h+1) a w) (.pair ρ (walkShared y z d)))))
      (firstTape (walkReply y kid r)) ((potential a-1)*F+walkWork a (h+1)) := by
  cases r with
  | none =>
    refine (Within.no Within.arg Within.literal).mono ?_
    unfold walkWork
    omega
  | some p =>
    obtain ⟨o,t⟩ := p
    let env := T.pair (nodeTree (some (o,t))) (.pair walkAfter
      (.pair (walkState (h+1) a w) (.pair ρ (walkShared y z d))))
    have arg : Within .arg env (nodeTree (some (o,t))) 2 := Within.arg
    have tag : Within (.fst (.fst (.fst .arg))) env (outcomeTree o).left 5 := arg.left.left.fst
    have ans := arg.left.left
    have tape : Within (.snd (.fst .arg)) env (.bits t) 4 := arg.left.right
    have noneYet := walkPack_counted (Within.literal (y := .nil)) tape
    have call : Within (.snd .outer) env (.pair ρ (walkShared y z d)) 4 := Within.outer.right
    have nRep : Within (.fst (.snd (.fst .outer))) env (num a) 6 := Within.outer.left.right.left
    have yRep : Within (.fst (.snd (.snd .outer))) env (num y) 6 := Within.outer.right.right.left
    have hRep : Within (.fst (.fst .outer)) env (num (h+1)) 5 := Within.outer.left.left
    have child := pred_visit hRep
    rw [Nat.add_sub_cancel] at child
    change Within walkAfter env _ _
    cases o with
    | one proof =>
      refine (Within.yes arg (Within.no tag noneYet)).mono ?_
      unfold walkWork
      omega
    | prime proof =>
      have compare := lt_apply yRep nRep
      have fit := min_le_right y.size a.size
      by_cases large : y<a
      · rw [decide_eq_true large] at compare
        have small : ¬a≤y := by omega
        simp only [walkReply,ite_eq_right small]
        refine (Within.yes arg (Within.yes tag (Within.no tag.snd (Within.yes compare noneYet)))).mono ?_
        unfold walkWork
        omega
      · rw [decide_eq_false large] at compare
        have small : a≤y := by omega
        simp only [walkReply,ite_eq_left small]
        have found := walkPack_counted (Within.mk nRep (Within.literal (y := .nil))) tape
        refine (Within.yes arg (Within.yes tag (Within.no tag.snd (Within.no compare found)))).mono ?_
        unfold walkWork
        omega
    | exhausted proof =>
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.yes tag.snd.snd
        (Within.yes tag.snd.snd.snd noneYet))))).mono ?_
      unfold walkWork
      omega
    | divide dv =>
      have divisor : Within (.fst (.snd (.fst (.fst .arg)))) env (num dv.val) 6 := ans.right.left
      have leftPos : 0<dv.val := by have := dv.property.1; omega
      have rightPos : 0<a/dv.val := by have := (divideFacts dv).1; omega
      have left := (calls dv.val leftPos dv.property.2.1 t).run call (Within.mk child (Within.mk divisor tape))
      have rhs := walk_second_counted (calls (a/dv.val) rightPos (divideFacts dv).2.1) (kid dv.val leftPos t)
      have closure := Within.mk (Within.literal (y := walkSecond)) (Within.mk call (Within.mk child (div_runtime nRep divisor)))
      have room : potential dv.val+potential (a/dv.val) ≤ potential a-1 := by have := split_room dv; omega
      have fit := Nat.mul_le_mul_right F room
      rw [Nat.add_mul] at fit
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.no tag.snd.snd
        (Within.app closure left rhs))))).mono ?_
      unfold walkWork
      omega
    | compress power =>
      have base : Within (.fst (.fst (.snd (.fst (.fst .arg))))) env (num power.base) 7 := ans.right.left.left
      have pos : 0<power.base := by have := power.base_ge; omega
      have work := (calls power.base pos power.base_lt t).run call (Within.mk child (Within.mk base tape))
      have room : potential power.base≤potential a-1 := by have := power_room power; omega
      have fit := Nat.mul_le_mul_right F room
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.yes tag.snd.snd
        (Within.no tag.snd.snd.snd work))))).mono ?_
      unfold walkWork
      omega

theorem first_run_reply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : BitScreenArithmeticGenusPrefix.Trial)
    (y L h a : ℕ) (pos : 0<a) (notOne : a≠1) (w : List Bool) :
    firstRun rh grh tn y L (h+1) a pos w =
      walkReply y (firstRun rh grh tn y L h) (BitScreenArithmeticGenusPrefix.node rh grh tn a y L pos w) := by
  rw [firstRun,ite_eq_right notOne]
  unfold thenRead walkReply
  cases BitScreenArithmeticGenusPrefix.node rh grh tn a y L pos w with
  | none => rfl
  | some r =>
    obtain ⟨o,t⟩ := r
    cases o <;> try rfl
    case divide d =>
      simp only [transform,thenRead,ret]
      cases firstRun rh grh tn y L h d.val _ t with
      | none => rfl
      | some p =>
        obtain ⟨l,s⟩ := p
        simp only [rightAnswer,Option.map,Option.bind]
        cases firstRun rh grh tn y L h (a/d.val) _ s <;> rfl

theorem walk_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {F N H : ℕ} (y L : ℕ)
    (cost : ∀ b ≤ N, nodePrice b (GuardedCantorRecognition.cutoff y) (SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L) +
      walkWork b H + 300 ≤ F)
    (h a : ℕ) (hh : h≤H) (ha : a≤N) (pos : 0<a) (w : List Bool) :
    Within walkCode (walkFrame h a y (GuardedCantorRecognition.cutoff y) (SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L) w)
      (firstTape (firstRun rh grh BitCantorBudgetedTrial.execute y L h a pos w)) (potential a*F) := by
  let z := GuardedCantorRecognition.cutoff y
  let d := SmallPart.trials (GuardedCantorRecognition.cutoffBits y) L
  induction h generalizing a w with
  | zero =>
    have noPrime : firstTreePrime y (SmallFactorDispatcher.leaf a pos)=none := by
      unfold SmallFactorDispatcher.leaf
      split
      · next eq => subst a; rfl
      · rfl
    have ready : Within (.fst .arg) (walkFrame 0 a y z d w) (num 0) 3 := Within.arg.left
    have tape : Within (.snd (.snd .arg)) (walkFrame 0 a y z d w) (.bits w) 4 := Within.arg.right.right
    rw [num_zero] at ready
    rw [firstRun,noPrime]
    have fits := Nat.mul_le_mul_right F (positive a)
    rw [Nat.one_mul] at fits
    refine (Within.no ready (walkPack_counted (Within.literal (y := .nil)) tape)).mono ?_
    have cap := cost a ha
    omega
  | succ h ih =>
    let env := walkFrame (h+1) a y z d w
    have ready : Within (.fst .arg) env (num (h+1)) 3 := Within.arg.left
    have nRep : Within (.fst (.snd .arg)) env (num a) 4 := Within.arg.right.left
    have tape : Within (.snd (.snd .arg)) env (.bits w) 4 := Within.arg.right.right
    have same := eq_apply nRep (Within.literal (y := num 1))
    have oneWidth : min a.size (1:ℕ).size ≤ 1 := (min_le_right _ _).trans (by decide)
    have unitPrice := cost a ha
    have positiveCost := Nat.mul_le_mul_right F (positive a)
    rw [Nat.one_mul] at positiveCost
    by_cases one : a=1
    · rw [firstRun,ite_eq_left one]
      rw [decide_eq_true one] at same
      refine (Within.positive ready (Nat.succ_pos h) (Within.yes same
        (walkPack_counted (Within.literal (y := .nil)) tape))).mono ?_
      omega
    · rw [first_run_reply rh grh _ y L h a pos one]
      rw [decide_eq_false one] at same
      have calls (b : ℕ) (p : 0<b) (lt : b<a) (t : List Bool) :
          Call (.pair walkCode (walkShared y z d)) (walkState h b t)
            (firstTape (firstRun rh grh BitCantorBudgetedTrial.execute y L h b p t)) (potential b*F) :=
        ⟨walkCode,walkShared y z d,rfl,ih b (by omega) (lt.le.trans ha) p t⟩
      have zRep : Within (.fst (.snd .outer)) env (num z) 5 := Within.outer.right.left
      have dRep : Within (.snd (.snd .outer)) env (num d) 5 := Within.outer.right.right
      have node := Within.app (Within.mk (Within.literal (y := nodeCode)) (Within.literal (y := .nil)))
        (Within.mk nRep (Within.mk zRep (Within.mk dRep tape))) (node_counted rh grh y L pos w (.pair nodeCode .nil))
      have next := walk_after_counted calls w (BitScreenArithmeticGenusPrefix.node rh grh BitCantorBudgetedTrial.execute a y L pos w)
      have fuel : walkWork a (h+1) ≤ walkWork a H := by
        have hsize := Nat.size_le_size hh
        unfold walkWork
        omega
      have eq : potential a*F=(potential a-1)*F+F := by
        conv_lhs => rw [show potential a=potential a-1+1 by have := positive a; omega]
        rw [Nat.add_mul,Nat.one_mul]
      rw [eq]
      refine (Within.positive ready (Nat.succ_pos h) (Within.no same (Within.app Within.lam node next))).mono ?_
      omega

end BitYPre
