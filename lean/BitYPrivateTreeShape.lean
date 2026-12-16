module

public import BitYPrivateTree
public import BitScreenArithmeticGate
import all BitCantorPaidTreeBound

@[expose] public section

/-! Reached split trees have proper power nodes, so neither the number
of constructors nor a stored exponent can outgrow the input width. -/
namespace BitYPrivate

open SmallPart (Tree)
open SmallFactorDispatcher (Outcome joined powered divideFacts)
open SmallFactorStreamedTrials (thenRead transform ret)
open BitCantorPaidTreeBound (potential)
open private log_split potential_eq positive from BitCantorPaidTreeBound

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def nodes : {a : ℕ} → Tree a → ℕ
  | _, .split _ _ l r => nodes l+nodes r+1
  | _, .power t _ => nodes t+1
  | _, _ => 1

def ReachedTree : {a : ℕ} → Tree a → Prop
  | _, .split _ _ l r => ReachedTree l ∧ ReachedTree r
  | _, @Tree.power a t k => 2≤a ∧ 1≤k ∧ ReachedTree t
  | _, _ => True

theorem reached_cast {a b : ℕ} (h : a=b) (t : Tree a) : ReachedTree (h ▸ t) ↔ ReachedTree t := by
  cases h
  rfl

theorem reached_after {a : ℕ} {kid : TreeKid} (ok : ∀ b pos w t tail,
    kid b pos w=some (t,tail) → ReachedTree t) (o : Outcome a) (w : List Bool)
    (t : Tree a) (tail : List Bool) :
    SmallFactorStreamedWalk.afterInput kid o w = some (t,tail) → ReachedTree t := by
  cases o with
  | one eq =>
    intro seen
    injection seen with h
    have same := congrArg Prod.fst h
    cases same
    exact (reached_cast eq.symm SmallPart.Tree.one).mpr trivial
  | prime hp =>
    intro seen
    injection seen with h
    have same := congrArg Prod.fst h
    cases same
    trivial
  | exhausted big =>
    intro seen
    injection seen with h
    have same := congrArg Prod.fst h
    cases same
    trivial
  | divide d =>
    simp only [SmallFactorStreamedWalk.afterInput,thenRead,transform,ret]
    rcases eq : kid d.val (by have := d.property.1; omega) w with _ | ⟨l,u⟩
    · intro h; contradiction
    · dsimp only
      have pos : 0<a/d.val := by have := (divideFacts d).1; omega
      rcases er : kid (a/d.val) pos u with _ | ⟨r,v⟩
      · intro h; contradiction
      · intro seen
        injection seen with h
        have same := congrArg Prod.fst h
        cases same
        exact (reached_cast (divideFacts d).2.2 (Tree.split d.property.1 (divideFacts d).1 l r)).mpr
          ⟨ok _ _ _ _ _ eq,ok _ _ _ _ _ er⟩
  | compress w₀ =>
    simp only [SmallFactorStreamedWalk.afterInput,transform,thenRead,ret]
    have pos : 0<w₀.base := by have := w₀.base_ge; omega
    rcases eq : kid w₀.base pos w with _ | ⟨r,u⟩
    · intro h; contradiction
    · intro seen
      injection seen with h
      have same := congrArg Prod.fst h
      cases same
      have eqn : w₀.base^(w₀.exponent-1+1)=a := by
        rw [Nat.sub_add_cancel (by have := w₀.exponent_ge; omega),w₀.eqn]
      exact (reached_cast eqn (Tree.power r (w₀.exponent-1))).mpr
        ⟨w₀.base_ge,by have := w₀.exponent_ge; omega,ok _ _ _ _ _ eq⟩

private theorem leaf_reached (a : ℕ) (pos : 0<a) : ReachedTree (SmallFactorDispatcher.leaf a pos) := by
  unfold SmallFactorDispatcher.leaf
  split
  · rename_i h; subst a; trivial
  · trivial

theorem genus_reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (trial : BitScreenArithmeticGenusPrefix.Trial)
    (y L h a : ℕ) (pos : 0<a) (w : List Bool) (t : Tree a) (tail : List Bool)
    (eq : BitScreenArithmeticGenusPrefix.run rh grh trial y L h a pos w=some (t,tail)) : ReachedTree t := by
  induction h generalizing a w tail with
  | zero =>
    change ret (SmallFactorDispatcher.leaf a pos) w=some (t,tail) at eq
    injection eq with hit
    have tree := congrArg Prod.fst hit
    cases tree
    exact leaf_reached a pos
  | succ h ih =>
    rw [BitScreenArithmeticGenusPrefix.run] at eq
    by_cases one : a=1
    · subst a
      rw [dite_eq_left rfl] at eq
      injection eq with hit
      have same := congrArg Prod.fst hit
      cases same
      trivial
    · rw [dite_eq_right one,thenRead] at eq
      cases got : BitScreenArithmeticGenusPrefix.node rh grh trial a y L pos w with
      | none => simp only [got] at eq; contradiction
      | some p =>
        obtain ⟨out,rest⟩ := p
        exact reached_after (kid := BitScreenArithmeticGenusPrefix.run rh grh trial y L h)
          (fun b p w t tail e => ih b p w t tail e) out rest t tail (by simpa only [got] using eq)

theorem fast_reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (B y L h a : ℕ) (pos : 0<a) (w : List Bool) (t : Tree a) (tail : List Bool)
    (eq : BitScreenArithmeticGate.walkInput rh grh test B y L h a pos w=some (t,tail)) : ReachedTree t := by
  induction h generalizing a w tail with
  | zero =>
    change ret (SmallFactorDispatcher.leaf a pos) w=some (t,tail) at eq
    injection eq with hit
    have tree := congrArg Prod.fst hit
    cases tree
    exact leaf_reached a pos
  | succ h ih =>
    rw [BitScreenArithmeticGate.walkInput,thenRead] at eq
    cases got : BitScreenArithmeticCursor.nodeInput rh grh test B y L a pos w with
    | none => simp only [got] at eq; contradiction
    | some p =>
      obtain ⟨out,rest⟩ := p
      exact reached_after (kid := BitScreenArithmeticGate.walkInput rh grh test B y L h)
        (fun b p w t tail e => ih b p w t tail e) out rest t tail (by simpa only [got] using eq)

theorem reached_nodes {a : ℕ} {t : Tree a} (ok : ReachedTree t) : nodes t≤potential a := by
  induction t with
  | one => exact positive _
  | prime => exact positive _
  | exhausted => exact positive _
  | @split a b ha hb l r ihl ihr =>
    obtain ⟨hl,hr⟩ := ok
    have l := ihl hl
    have r := ihr hr
    have la : 1≤Nat.log 2 a := Nat.le_log_of_pow_le (by decide : 1<2) ha
    have lb : 1≤Nat.log 2 b := Nat.le_log_of_pow_le (by decide : 1<2) hb
    have ab : 2≤a*b := ha.trans (Nat.le_mul_of_pos_right a (by omega))
    have step := log_split (show 0<a by omega) (show 0<b by omega)
    rw [potential_eq ha] at l
    rw [potential_eq hb] at r
    rw [nodes,potential_eq ab]
    omega
  | @power a t k ih =>
    obtain ⟨ha,hk,ht⟩ := ok
    have pos : 0<a := by omega
    have child : a≤a^(k+1) := by simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1≤k+1 by omega)
    have square : a*a≤a^(k+1) := by simpa only [pow_two] using Nat.pow_le_pow_right pos (show 2≤k+1 by omega)
    have bound := (log_split pos pos).trans (Nat.log_mono_right (b := 2) square)
    have pa : 1≤Nat.log 2 a := Nat.le_log_of_pow_le (by decide : 1<2) ha
    have below := ih ht
    rw [potential_eq ha] at below
    rw [nodes,potential_eq (ha.trans child)]
    omega

end BitYPrivate
