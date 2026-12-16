module

public import BitYLastBackend

@[expose] public section

/-! Price the two list passes in the installed reconstruction selector.
The zip stops at the shorter input. Filter-map pays each predicate once. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
variable {α β : Type} {R : Rel α} {S : Rel β} {x y f : T}
  {xs : List α} {ys : List β} {K : ℕ}

def zipEnv (x y b ρ : T) :=
  push (.pair x (.pair y (.pair pairCode.right b))) zipBody ρ

theorem zip_run (hx : RL R xs x) (hy : RL S ys y) (b ρ : T) :
    ∃ v, Within zipBody (zipEnv x y b ρ) v (80*xs.length+12) ∧
      RL (RP R S) (xs.zip ys) v := by
  induction xs generalizing x y ys with
  | nil =>
    change x=.nil at hx
    subst x
    exact ⟨_,(Within.no Within.arg.left .literal).mono (by simp),rfl⟩
  | cons t ts ih =>
    obtain ⟨z,u,rfl,rz,ru⟩ := hx
    cases ys with
    | nil =>
      change y=.nil at hy
      subst y
      exact ⟨_,(Within.yes Within.arg.left (Within.no Within.arg.right.left .literal)).mono
        (by simp),rfl⟩
    | cons w ws =>
      obtain ⟨v,s,rfl,rv,rs⟩ := hy
      obtain ⟨l,next,rel⟩ := ih ru rs
      have h := within_eval% zipBody at (zipEnv (.pair z u) (.pair v s) b ρ) using [next]
      exact ⟨_,h.mono (by simp; omega),_,_,rfl,⟨_,_,rfl,rz,rv⟩,rel⟩

def filterEnv (f x ρ : T) :=
  push x filterMapBody (push f (.lam filterMapBody) ρ)

def Select (R : Rel α) (S : Rel β) (fn : α → Option β) (f : T) (K : ℕ) :=
  ∀ a x, R a x → ∃ y, Call f x y K ∧ RO S (fn a) y

theorem filter_run {fn : α → Option β} (ok : Select R S fn f K)
    (hx : RL R xs x) (ρ : T) :
    ∃ v, Within filterMapBody (filterEnv f x ρ) v ((K+75)*xs.length+10) ∧
      RL S (xs.filterMap fn) v := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at hx
    subst x
    exact ⟨_,(Within.no Within.arg .literal).mono (by simp),rfl⟩
  | cons t ts ih =>
    obtain ⟨z,u,rfl,rz,ru⟩ := hx
    obtain ⟨l,next,rel⟩ := ih ru
    obtain ⟨y,c,r⟩ := ok _ _ rz
    let e := filterEnv f (.pair z u) ρ
    have fnc : Within (.fst .outer) e f 4 := Within.outer.left
    have arg : Within (.fst .arg) e z 3 := Within.arg.left
    have call := c.run fnc arg
    rw [List.filterMap_cons]
    cases q : fn t with
    | none =>
      rw [q] at r
      change y=.nil at r
      subst y
      have h := within_eval% filterMapBody at e using [call,next]
      exact ⟨_,h.mono (by rw [List.length_cons,Nat.mul_succ]; omega),rel⟩
    | some a =>
      rw [q] at r
      obtain ⟨v,rfl,hv⟩ := r
      have h := within_eval% filterMapBody at e using [call,next]
      exact ⟨_,h.mono (by rw [List.length_cons,Nat.mul_succ]; omega),_,_,rfl,hv,rel⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.filter_run
