module

public import BitYCost
public import BitYArithmeticPow
public import BitYDelayCost

@[expose] public section

/-! Count the decision wrappers that are present in the emitted
preliminary code, including arguments evaluated before branching. -/
noncomputable section
namespace BitYPre

open BitXCode BitXHeap.Tree BitYCost

theorem indexed (i : ℕ) {ρ x : T} (h : ((fun t : T => t.right.right)^[i] ρ).left = x) :
    Within (index i) ρ x (2*i+2) := exact_cost (BitYTrie.frame_counted i x h)

theorem pow_apply {x y ρ : T} {m n p q : ℕ} (a : Within x ρ (num m) p) (b : Within y ρ (num n) q) :
    Within (.app (.app powCode x) y) ρ (num (m^n)) (p+q+BitYArithmetic.powCost m n) := by
  obtain ⟨i,hi,a⟩ := a
  obtain ⟨j,hj,b⟩ := b
  have h : Within (.app (.app powCode x) y) ρ (num (m^n)) (i+j+BitYArithmetic.powCost m n) :=
    BitYArithmetic.pow_counted a b
  exact h.mono (by omega)

theorem add_apply {x y ρ : T} {m n p q : ℕ} (a : Within x ρ (num m) p) (b : Within y ρ (num n) q) :
    Within (.app (.app addCode x) y) ρ (num (m+n)) (p+q+15*m.size+64*n.size+24) := by
  obtain ⟨i,hi,a⟩ := a
  obtain ⟨j,hj,b⟩ := b
  have h : Within (.app (.app addCode x) y) ρ (num (m+n)) (i+j+15*m.size+64*n.size+24) :=
    BitYArithmetic.add_counted a b
  exact h.mono (by omega)

theorem le_apply {x y ρ : T} {m n p q : ℕ} (a : Within x ρ (num m) p) (b : Within y ρ (num n) q) :
    Within (.app (.app leCode x) y) ρ (.bit (decide (m≤n))) (p+q+38*min m.size n.size+37) := by
  obtain ⟨i,hi,a⟩ := a
  obtain ⟨j,hj,b⟩ := b
  have h : Within (.app (.app leCode x) y) ρ (.bit (decide (m≤n))) (i+j+38*min m.size n.size+37) :=
    BitYArithmetic.le_counted a b
  exact h.mono (by omega)

theorem lt_apply {x y ρ : T} {m n p q : ℕ} (a : Within x ρ (num m) p) (b : Within y ρ (num n) q) :
    Within (.app (.app ltCode x) y) ρ (.bit (decide (m<n))) (p+q+38*min m.size n.size+37) := by
  obtain ⟨i,hi,a⟩ := a
  obtain ⟨j,hj,b⟩ := b
  have h : Within (.app (.app ltCode x) y) ρ (.bit (decide (m<n))) (i+j+38*min m.size n.size+37) :=
    BitYArithmetic.lt_counted a b
  exact h.mono (by omega)

theorem eq_apply {x y ρ : T} {m n p q : ℕ} (a : Within x ρ (num m) p) (b : Within y ρ (num n) q) :
    Within (.app (.app eqCode x) y) ρ (.bit (decide (m=n))) (p+q+76*min m.size n.size+100) := by
  obtain ⟨i,hi,a⟩ := a
  obtain ⟨j,hj,b⟩ := b
  have h : Within (.app (.app eqCode x) y) ρ (.bit (decide (m=n))) (i+j+76*min m.size n.size+100) :=
    BitYArithmetic.eq_counted a b
  exact h.mono (by omega)

theorem succ_apply {x ρ : T} {n p : ℕ} (a : Within x ρ (num n) p) :
    Within (.app succCode x) ρ (num (n+1)) (p+15*n.size+6) := by
  obtain ⟨i,hi,a⟩ := a
  have h : Within (.app succCode x) ρ (num (n+1)) (i+15*n.size+6) := BitYArithmetic.succ_counted a
  exact h.mono (by omega)

theorem mod_apply {x y ρ : T} {m n p q : ℕ} (a : Within x ρ (num m) p) (b : Within y ρ (num n) q) :
    Within (.app (.app modCode x) y) ρ (num (m%n)) (p+q+BitYArithmetic.divCost m n+31) := by
  obtain ⟨i,hi,a⟩ := a
  obtain ⟨j,hj,b⟩ := b
  obtain ⟨c,hc,h⟩ := BitYArithmetic.mod_counted a b
  exact ⟨c,by omega,h⟩

theorem bool_branch {p ρ lo hi x y : T} {b : Bool} {cost lc hc : ℕ}
    (btest : Within p ρ (.bit b) cost) (ln : Within lo ρ x lc) (hn : Within hi ρ y hc) :
    Within (.branch p lo hi) ρ (if b then y else x) (cost+max lc hc+1) := by
  cases b
  · exact (Within.no btest ln).mono (by omega)
  · exact (Within.yes btest hn).mono (by omega)

theorem bool_rec {p q r ρ a b : T} {x : Bool} {ca cb cx : ℕ}
    (lo : Within p ρ a ca) (hi : Within q ρ b cb) (test : Within r ρ (.bit x) cx) :
    Within (.app (.app (.app boolRecCode p) q) r) ρ (if x then b else a) (ca+cb+cx+15) := by
  unfold boolRecCode
  let body := T.branch .arg (.fst (.snd (.snd .outer))) (.fst .outer)
  let cap := T.pair b (.pair (.lam body) (.pair a (.pair (.lam (.lam body)) ρ)))
  have final : Within body (.pair (.bit x) (.pair body cap)) (if x then b else a) 9 := by
    cases x
    · exact Within.no Within.arg Within.outer.right.right.left
    · exact (Within.yes Within.arg Within.outer.left).mono (by decide)
  exact (Within.app (Within.app (Within.app Within.lam lo Within.lam) hi Within.lam) test final).mono (by omega)

end BitYPre
