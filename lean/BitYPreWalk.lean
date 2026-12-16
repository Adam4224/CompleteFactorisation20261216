module

public import BitCantorPaidTreeBound
public import Batteries.Tactic.OpenPrivate
import all BitCantorPaidTreeBound

@[expose] public section

/-! The reached recursion of the preliminary, including a failed node
read or either failed child. The entered subtrees use a logarithmic
potential even when the numeric fuel is still large. -/
noncomputable section
namespace BitYPre

open BitScreenArithmeticGenusPrefix (Trial node run)
open SmallFactorDispatcher (Outcome divideFacts)
open BitCantorPaidTreeBound (potential)
open private split_room power_room positive from BitCantorPaidTreeBound

def reachedNodes (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial) (y L : ℕ) :
    ℕ → (a : ℕ) → 0<a → List Bool → ℕ
  | 0,_,_,_ => 1
  | h+1,a,pos,w =>
    if a=1 then 1 else
      match node rh grh tn a y L pos w with
      | none => 1
      | some (.divide d,tail) =>
        let leftPos : 0<d.val := by have := d.property.1; omega
        let rightPos : 0<a/d.val := by have := (divideFacts d).1; omega
        let leftCount := reachedNodes rh grh tn y L h d.val leftPos tail
        match run rh grh tn y L h d.val leftPos tail with
        | none => 1+leftCount
        | some (_,rest) => 1+leftCount+reachedNodes rh grh tn y L h (a/d.val) rightPos rest
      | some (.compress p,tail) =>
        1+reachedNodes rh grh tn y L h p.base (by have := p.base_ge; omega) tail
      | some (.one _,_) | some (.prime _,_) | some (.exhausted _,_) => 1

theorem reachedNodes_le (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial)
    (y L h a : ℕ) (pos : 0<a) (w : List Bool) : reachedNodes rh grh tn y L h a pos w ≤ potential a := by
  induction h generalizing a w with
  | zero => exact positive _
  | succ h ih =>
    rw [reachedNodes]
    split
    · exact positive _
    cases nxt : node rh grh tn a y L pos w with
    | none => simp only [nxt]; exact positive _
    | some r =>
      obtain ⟨out,tail⟩ := r
      cases out with
      | one | prime | exhausted => simp only [nxt]; exact positive _
      | divide d =>
        simp only [nxt]
        have room := split_room d
        have left := ih d.val (by have := d.property.1; omega) tail
        split
        · omega
        · next x rest _ =>
          have right := ih (a/d.val) (by have := (divideFacts d).1; omega) rest
          omega
      | compress p =>
        simp only [nxt]
        have room := power_room p
        have child := ih p.base (by have := p.base_ge; omega) tail
        omega

theorem potential_size (a : ℕ) : potential a ≤ 2*a.size+1 := by
  have h : Nat.log 2 a ≤ a.size := by
    by_cases z : a=0
    · simp [z]
    · exact (Nat.log_lt_of_lt_pow z (Nat.lt_size_self a)).le
  unfold potential
  omega

theorem walk_enough_fuel (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (tn : Trial)
    (y L h j a : ℕ) (pos : 0<a) (left : potential a ≤ h) (right : potential a ≤ j) :
    run rh grh tn y L h a pos = run rh grh tn y L j a pos := by
  induction h generalizing j a with
  | zero => have := positive a; omega
  | succ h ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by have := positive a; omega)
    rw [run,run]
    split
    · rfl
    apply congrArg (SmallFactorStreamedTrials.thenRead _)
    funext out
    cases out with
    | one | prime | exhausted => rfl
    | divide d =>
      have room := split_room d
      have lhs : run rh grh tn y L h d.val (by have := d.property.1; omega) =
          run rh grh tn y L j d.val (by have := d.property.1; omega) := ih j _ _ (by omega) (by omega)
      have rhs : run rh grh tn y L h (a/d.val) (by have := (divideFacts d).1; omega) =
          run rh grh tn y L j (a/d.val) (by have := (divideFacts d).1; omega) := ih j _ _ (by omega) (by omega)
      dsimp only [SmallFactorStreamedWalk.afterInput]
      rw [lhs,rhs]
    | compress p =>
      have room := power_room p
      have eq : run rh grh tn y L h p.base (by have := p.base_ge; omega) =
          run rh grh tn y L j p.base (by have := p.base_ge; omega) := ih j _ _ (by omega) (by omega)
      dsimp only [SmallFactorStreamedWalk.afterInput]
      rw [eq]

end BitYPre
