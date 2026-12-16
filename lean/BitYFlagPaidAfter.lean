module

public import BitYFlagPaidSplit
import all BitCantorPaidTreeBound
import all BitYPrivateTreeCost

@[expose] public section

/-! A reached node pays for its children, including the first receipt
on a truncated split and the complete power-tree receipt. -/
noncomputable section
namespace BitYFlagPaid
open BitXCode BitYCost BitYPre BitYPrivate
open BitCantorPaidTree (Receipt Kids after consume walk atNode)
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open private split_room power_room positive node_mono after_bound from BitCantorPaidTreeBound
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option autoImplicit false

open private divide_runtime from BitYPrivateTreeCost

def reply (kid : Kids) {a : ℕ} : Option (Outcome a × List Bool) → Result a
  | none => ⟨0,none⟩
  | some (o,t) => after kid o t

private theorem reply_divide {a : ℕ} (kid : Kids) (d : SmallFactorBranch.Divisor a)
    (lp : 0<d.val) (rp : 0<a/d.val) (t : List Bool) :
    encode (reply kid (some (.divide d,t))) =
    encode (combine d.property.1 (divideFacts d).1 (kid d.val lp t) (kid (a/d.val) rp)) := by
  simp only [reply,after,combine,BitCantorPaidTree.map,consume,encode]
  cases (kid d.val lp t).out with
  | none => rfl
  | some p =>
    obtain ⟨l,w⟩ := p
    dsimp only
    cases (kid (a/d.val) rp w).out with
    | none => rfl
    | some r =>
      obtain ⟨u,last⟩ := r
      simp only [BitCantorPaidTree.ret,treeTape,joined,smallTree_cast]

private theorem reply_power {a : ℕ} (kid : Kids) (p : SmallFactorPreparation.Power a)
    (pos : 0<p.base) (t : List Bool) :
    encode (reply kid (some (.compress p,t))) =
    .pair (num (kid p.base pos t).paid)
      (treeTape ((kid p.base pos t).out.map (fun (u,w) => (SmallPart.Tree.power u (p.exponent-1),w)))) := by
  simp only [reply,after,BitCantorPaidTree.map,consume,encode]
  cases (kid p.base pos t).out with
  | none => rfl
  | some x =>
    obtain ⟨u,w⟩ := x
    simp only [Nat.add_zero,BitCantorPaidTree.ret,Option.map_some,treeTape,powered,smallTree_cast]

def afterPay : T :=
  let old := T.fst .outer
  let call := T.snd .outer
  let child := T.app predCode (.fst old)
  let a := T.fst (.snd old)
  let encoded := T.fst (.fst .arg)
  let tape := T.snd (.fst .arg)
  let tag := T.fst encoded
  let data := T.fst (.snd encoded)
  let quiet := walkPack (.literal .nil) tape
  let prime := walkPack (.mk (.literal (.tag 0)) a) tape
  let exhausted := walkPack (.mk (.literal (.tag 1)) a) tape
  let other := T.app (.app divCode a) data
  let split := T.app (.mk (.literal secondPay) (.mk call (.mk child (.mk data other))))
    (.app call (.mk child (.mk data tape)))
  let base := T.fst data
  let exp := T.app predCode (.fst (.snd data))
  let compress := T.app (.mk (.literal powerPay) (.mk base exp))
    (.app call (.mk child (.mk base tape)))
  let done := fun (e : T) => T.mk (.literal (num 0)) e
  .branch .arg (done (.literal .nil))
    (.branch tag (done quiet)
      (.branch (.snd tag) (done prime)
        (.branch (.snd (.snd tag)) split
          (.branch (.snd (.snd (.snd tag))) compress (done exhausted)))))

theorem after_counted {h a F W : ℕ} {ρ cap : T} {kid : Kids}
    (calls : ∀ b (pos : 0<b), b<a → ∀ t,
      Call (.pair ρ cap) (walkState h b t) (encode (kid b pos t)) (potential b*F))
    (widths : ∀ b (pos : 0<b), b<a → ∀ t,(kid b pos t).paid.size≤W)
    (w : List Bool) (r : Option (Outcome a × List Bool)) :
    Within afterPay (.pair (nodeTree r) (.pair afterPay
      (.pair (walkState (h+1) a w) (.pair ρ cap))))
      (encode (reply kid r)) ((potential a-1)*F+walkWork a (h+1)+79*W+240) := by
  cases r with
  | none =>
    refine (Within.no Within.arg (Within.mk Within.literal Within.literal)).mono ?_
    unfold walkWork
    omega
  | some p =>
    obtain ⟨o,t⟩ := p
    let env := T.pair (nodeTree (some (o,t))) (.pair afterPay
      (.pair (walkState (h+1) a w) (.pair ρ cap)))
    have arg : Within .arg env (nodeTree (some (o,t))) 2 := Within.arg
    have tag : Within (.fst (.fst (.fst .arg))) env (outcomeTree o).left 5 := arg.left.left.fst
    have ans := arg.left.left
    have tape : Within (.snd (.fst .arg)) env (.bits t) 4 := arg.left.right
    have quiet := walkPack_counted (Within.literal (y := .nil)) tape
    have call : Within (.snd .outer) env (.pair ρ cap) 4 := Within.outer.right
    have aRep : Within (.fst (.snd (.fst .outer))) env (num a) 6 := Within.outer.left.right.left
    have hRep : Within (.fst (.fst .outer)) env (num (h+1)) 5 := Within.outer.left.left
    have child := pred_visit hRep
    rw [Nat.add_sub_cancel] at child
    change Within afterPay env _ _
    cases o with
    | one eq =>
      have cast : smallTree (eq ▸ SmallPart.Tree.one : SmallPart.Tree a)=.nil :=
        smallTree_cast eq.symm _
      change Within afterPay env (.pair (num 0) (.pair (.pair (smallTree (eq ▸ SmallPart.Tree.one : SmallPart.Tree a)) (.bits t)) .nil)) _
      rw [cast]
      refine (Within.yes arg (Within.no tag (Within.mk Within.literal quiet))).mono ?_
      unfold walkWork
      omega
    | prime proof =>
      have prime := walkPack_counted (Within.mk (Within.literal (y := .tag 0)) aRep) tape
      refine (Within.yes arg (Within.yes tag (Within.no tag.snd (Within.mk Within.literal prime)))).mono ?_
      unfold walkWork
      omega
    | exhausted proof =>
      have exhausted := walkPack_counted (Within.mk (Within.literal (y := .tag 1)) aRep) tape
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.yes tag.snd.snd
        (Within.yes tag.snd.snd.snd (Within.mk Within.literal exhausted)))))).mono ?_
      unfold walkWork
      omega
    | divide dv =>
      have divisor : Within (.fst (.snd (.fst (.fst .arg)))) env (num dv.val) 6 := ans.right.left
      have lp : 0<dv.val := by have := dv.property.1; omega
      have rp : 0<a/dv.val := by have := (divideFacts dv).1; omega
      have left := (calls dv.val lp dv.property.2.1 t).run call (Within.mk child (Within.mk divisor tape))
      have rhs := charge_second (calls (a/dv.val) rp (divideFacts dv).2.1)
        dv.property.1 (divideFacts dv).1 (kid dv.val lp t)
        (widths _ lp dv.property.2.1 t) (widths _ rp (divideFacts dv).2.1)
      have closure := Within.mk (Within.literal (y := secondPay))
        (Within.mk call (Within.mk child (Within.mk divisor (divide_runtime aRep divisor))))
      have room : potential dv.val+potential (a/dv.val) ≤ potential a-1 := by have := split_room dv; omega
      have fit := Nat.mul_le_mul_right F room
      rw [Nat.add_mul] at fit
      rw [reply_divide kid dv lp rp t]
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.no tag.snd.snd
        (Within.app closure left rhs))))).mono ?_
      unfold walkWork
      omega
    | compress p =>
      have base : Within (.fst (.fst (.snd (.fst (.fst .arg))))) env (num p.base) 7 := ans.right.left.left
      have e : Within (.fst (.snd (.fst (.snd (.fst (.fst .arg)))))) env (num p.exponent) 8 := ans.right.left.right.left
      have exp := pred_visit e
      have pos : 0<p.base := by have := p.base_ge; omega
      have work := (calls p.base pos p.base_lt t).run call (Within.mk child (Within.mk base tape))
      have room : potential p.base≤potential a-1 := by have := power_room p; omega
      have fit := Nat.mul_le_mul_right F room
      have expWidth : p.exponent.size≤a.size := Nat.size_le_size (calc
        _ ≤ 2^p.exponent := (Nat.lt_two_pow_self (n := p.exponent)).le
        _ ≤ p.base^p.exponent := Nat.pow_le_pow_left p.base_ge _
        _ = a := p.eqn)
      rw [reply_power kid p pos t]
      have fn := Within.mk (Within.literal (y := powerPay)) (Within.mk base exp)
      have sub := Within.app fn work (charge_power (p.exponent-1) (kid p.base pos t))
      refine (Within.yes arg (Within.yes tag (Within.yes tag.snd (Within.yes tag.snd.snd
        (Within.no tag.snd.snd.snd sub))))).mono ?_
      unfold walkWork
      omega


end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.after_counted
