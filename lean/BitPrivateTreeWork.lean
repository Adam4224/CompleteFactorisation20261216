module

public import BitPrivateReportInput
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Bound actual factor-tree visits by the gate argument's bit length.
A failed prime search is a charged leaf. -/
namespace BitPrivateTreeWork

open SmallFactorDispatcher SmallFactorStreamedTrials
set_option maxHeartbeats 1050000

def nodes : {a : ℕ} → SmallPart.Tree a → ℕ
  | _, .one => 1
  | _, .prime _ _ => 1
  | _, .exhausted _ _ => 1
  | _, .split _ _ l r => nodes l + nodes r + 1
  | _, .power t _ => nodes t + 1

def strict : {a : ℕ} → SmallPart.Tree a → Prop
  | _, .one => True
  | _, .prime _ _ => True
  | _, .exhausted _ _ => True
  | _, .split _ _ l r => strict l ∧ strict r
  | _, @SmallPart.Tree.power a t k => strict t ∧ 2 ≤ a ∧ 2 ≤ k+1

theorem cast_strict {a b : ℕ} (eq : a = b) (t : SmallPart.Tree a) :
    strict (eq ▸ t) ↔ strict t := by subst b; rfl

private theorem log_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 (a*b) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 ha.ne') (Nat.pow_log_le_self 2 hb.ne')

private theorem log_power {a e : ℕ} (ha : 2 ≤ a) (he : 2 ≤ e) :
    Nat.log 2 a + 1 ≤ Nat.log 2 (a^e) := by
  have positive : 0 < a := by omega
  rw [←Nat.log_mul_base (by decide : 1 < 2) positive.ne']
  apply Nat.log_mono_right
  exact (Nat.mul_le_mul_left a ha).trans
    (by simpa only [pow_two] using Nat.pow_le_pow_right positive he)

theorem nodes_le {a : ℕ} (t : SmallPart.Tree a) (valid : strict t) (atLeast : 2 ≤ a) :
    nodes t + 1 ≤ 2 * Nat.log 2 a := by
  induction t with
  | one => omega
  | prime p cert =>
    have room := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ p from atLeast)
    dsimp only [nodes]
    omega
  | exhausted a high =>
    have room := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ a from high)
    dsimp only [nodes]
    omega
  | @split a b ha hb l r il ir =>
    obtain ⟨hl, hr⟩ := valid
    have left := il hl ha
    have right := ir hr hb
    have room := log_split (show 0 < a by omega) (show 0 < b by omega)
    dsimp only [nodes]
    omega
  | @power a t k ih =>
    obtain ⟨old, ha, hk⟩ := valid
    have inner := ih old ha
    have room := log_power ha hk
    dsimp only [nodes]
    omega

theorem leaf_strict (a : ℕ) (pa : 0 < a) : strict (leaf a pa) := by
  unfold leaf
  split
  · exact (cast_strict _ _).mpr trivial
  · trivial

private theorem joined_strict {a : ℕ} (d : SmallFactorBranch.Divisor a)
    (l : SmallPart.Tree d.val) (r : SmallPart.Tree (a/d.val)) (hl : strict l) (hr : strict r) :
    strict (joined d l r) := by
  unfold joined
  exact (cast_strict _ _).mpr ⟨hl,hr⟩

private theorem powered_strict {a : ℕ} (p : SmallFactorPreparation.Power a)
    (t : SmallPart.Tree p.base) (ht : strict t) : strict (powered p t) := by
  unfold powered
  exact (cast_strict _ _).mpr ⟨ht, p.base_ge, by have := p.exponent_ge; omega⟩

private theorem after_strict {a : ℕ}
    (kid : ∀ p : ℕ, 0 < p → Input (SmallPart.Tree p))
    (law : ∀ p hp bits t tail, kid p hp bits = some (t, tail) → strict t)
    (out : Outcome a) (bits tail : List Bool) (t : SmallPart.Tree a)
    (run : SmallFactorStreamedWalk.afterInput kid out bits = some (t, tail)) : strict t := by
  cases out with
  | one eq =>
    simp only [SmallFactorStreamedWalk.afterInput, ret, Option.some.injEq, Prod.mk.injEq] at run
    rw [←run.1]
    exact (cast_strict _ _).mpr trivial
  | prime hp =>
    simp only [SmallFactorStreamedWalk.afterInput, ret, Option.some.injEq, Prod.mk.injEq] at run
    rw [←run.1]
    trivial
  | exhausted hp =>
    simp only [SmallFactorStreamedWalk.afterInput, ret, Option.some.injEq, Prod.mk.injEq] at run
    rw [←run.1]
    trivial
  | divide d =>
    have dp : 0 < d.val := by have := d.property.1; omega
    have qp : 0 < a/d.val := by have := (divideFacts d).1; omega
    cases left : kid d.val dp bits with
    | none => simp [SmallFactorStreamedWalk.afterInput, thenRead, left] at run
    | some hit =>
      rcases hit with ⟨l, rest⟩
      cases right : kid (a/d.val) qp rest with
      | none => simp [SmallFactorStreamedWalk.afterInput, thenRead, transform, left, right] at run
      | some returned =>
        rcases returned with ⟨r, spare⟩
        simp only [SmallFactorStreamedWalk.afterInput, thenRead, transform, left, right, ret,
          Option.some.injEq, Prod.mk.injEq] at run
        rw [←run.1]
        exact joined_strict d l r (law _ _ _ _ _ left) (law _ _ _ _ _ right)
  | compress p =>
    have pp : 0 < p.base := by have := p.base_ge; omega
    cases next : kid p.base pp bits with
    | none => simp [SmallFactorStreamedWalk.afterInput, transform, thenRead, next] at run
    | some hit =>
      rcases hit with ⟨c, rest⟩
      simp only [SmallFactorStreamedWalk.afterInput, transform, thenRead, next, ret,
        Option.some.injEq, Prod.mk.injEq] at run
      rw [←run.1]
      exact powered_strict p c (law _ _ _ _ _ next)

theorem genus_strict (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (genus : BitScreenArithmeticGenusPrefix.Trial) (y L h a : ℕ) (pa : 0 < a)
    (bits tail : List Bool) (t : SmallPart.Tree a)
    (run : BitScreenArithmeticGenusPrefix.run rh grh genus y L h a pa bits = some (t, tail)) : strict t := by
  induction h generalizing a bits tail with
  | zero =>
    simp only [BitScreenArithmeticGenusPrefix.run, ret, Option.some.injEq, Prod.mk.injEq] at run
    rw [←run.1]
    exact leaf_strict a pa
  | succ h ih =>
    by_cases one : a = 1
    · simp only [BitScreenArithmeticGenusPrefix.run, dif_pos one, ret, Option.some.injEq,
        Prod.mk.injEq] at run
      rw [←run.1]
      exact (cast_strict _ _).mpr trivial
    · simp only [BitScreenArithmeticGenusPrefix.run, dif_neg one, thenRead] at run
      cases step : BitScreenArithmeticGenusPrefix.node rh grh genus a y L pa bits with
      | none => simp [step] at run
      | some hit =>
        rcases hit with ⟨out, rest⟩
        simp only [step] at run
        exact after_strict _ (fun p hp ws tr last seen => ih p hp ws last tr seen) out rest tail t run

theorem fast_strict (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (B y L h a : ℕ) (pa : 0 < a)
    (bits tail : List Bool) (t : SmallPart.Tree a)
    (run : BitScreenArithmeticGate.walkInput rh grh test B y L h a pa bits = some (t, tail)) : strict t := by
  induction h generalizing a bits tail with
  | zero =>
    simp only [BitScreenArithmeticGate.walkInput, ret, Option.some.injEq, Prod.mk.injEq] at run
    rw [←run.1]
    exact leaf_strict a pa
  | succ h ih =>
    simp only [BitScreenArithmeticGate.walkInput, thenRead] at run
    cases step : BitScreenArithmeticCursor.nodeInput rh grh test B y L a pa bits with
    | none => simp [step] at run
    | some hit =>
      rcases hit with ⟨out, rest⟩
      simp only [step] at run
      exact after_strict _ (fun p hp ws tr last seen => ih p hp ws last tr seen) out rest tail t run

end BitPrivateTreeWork

set_option linter.hashCommand false in
#print axioms BitPrivateTreeWork.genus_strict
set_option linter.hashCommand false in
#print axioms BitPrivateTreeWork.fast_strict
