module

public import BitYReconstructRationalCombine
public import BitYReconstructProductDebit
public import BitPublicRationalReserve

@[expose] public section

/-! Read the maximum of the cached key lengths in encounter order.
The combined stream keeps original keys and bounded exponents. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre BitYFeasible
open NativeMixedLedger (Family)
open LiteralPublicRational (Entry sorted combine code)
open BitPublicBackendClock (keyWidths combineRun combine_value rationalRun)
open BitPublicRationalReserve (exponentMass)
open BitPublicModularClock (rationalFold)
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000
variable {A n k C B W i j l m u : ℕ} {family : Family n k}
variable {M N K F P ρ f : T} {xs : List Entry}

namespace Rational

theorem group_bounds (A : ℕ) (keys : keyWidths xs ≤ W) (mass : (exponentMass xs).size ≤ W) :
    ∀ e ∈ (combineRun A (sorted xs)).1, (code e.1).size ≤ W ∧ e.2.natAbs.size ≤ W := by
  rw [combine_value]
  intro e he
  obtain ⟨v,hv,hkey⟩ := List.mem_map.mp (LiteralPublicRational.keys he)
  have key := key_widths_le xs v ((LiteralPublicRational.sorted_perm xs).mem_iff.mp hv)
  rw [hkey] at key
  have bound := (BitPublicRationalReserve.exponent_member _ _ he).trans
    ((BitPublicRationalReserve.combine_mass _).trans (BitPublicRationalReserve.sorted_mass xs).le)
  exact ⟨key.trans keys,(Nat.size_le_size bound).trans mass⟩

def widthStep :=
  let w := entryWidth T.arg.fst.fst
  ((leCode.app T.arg.snd).app w).branch T.arg.snd w
def widthLoop := T.arg.fst.branch T.arg.snd
  (T.self.app (T.arg.fst.snd.mk widthStep))
def widths (P : T) := widthLoop.lam.app (P.mk (natural 1))
def maximum (xs : List Entry) (a : ℕ) := xs.foldl (fun w p=>max w (code p.1).size) a

theorem le_maximum (xs : List Entry) (a : ℕ) : a ≤ maximum xs a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons e xs ih => exact (le_max_left a _).trans (ih _)

theorem width_loop (a : ℕ) (keys : maximum xs a ≤ W) (ρ : T) :
    Within widthLoop (push ((listTree entryTree xs).pair (num a)) widthLoop ρ)
      (num (maximum xs a)) ((120*W+100)*xs.length+10) := by
  induction xs generalizing a with
  | nil => exact (Within.no Within.arg.left Within.arg.right).mono (by simp)
  | cons e xs ih =>
    let b := (code e.1).size
    have arg := Within.arg (x:=(listTree entryTree (e::xs)).pair (num a)) (f:=.pair widthLoop ρ)
    have w := size_apply (a:=code e.1) arg.left.left.left
    have test := le_apply arg.right w
    have wa := (le_maximum (e::xs) a).trans keys
    have wb := (le_max_right a b).trans ((le_maximum xs (max a b)).trans keys)
    have mn := (min_le_left a.size b.size).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
    have sel : Within widthStep (push ((listTree entryTree (e::xs)).pair (num a)) widthLoop ρ)
        (num (max a b)) (120*W+65) := by
      by_cases ok : a≤b
      · rw [max_eq_right ok]
        rw [decide_eq_true ok] at test
        exact (Within.yes test w).mono (by unfold b at *; omega)
      · rw [max_eq_left (by omega : b≤a)]
        rw [decide_eq_false ok] at test
        exact (Within.no test arg.right).mono (by unfold b at *; omega)
    have go := ih (max a b) keys
    exact (Within.yes arg.left (Within.app Within.self (Within.mk arg.left.right sel) go)).mono
      (by rw [List.length_cons,Nat.mul_succ]; omega)

theorem widths_counted (h : Within P ρ (listTree entryTree xs) i) (keys : keyWidths xs ≤ W) :
    Within (widths P) ρ (num (keyWidths xs)) (i+(120*W+100)*xs.length+15) :=
  (Within.app .lam (Within.mk h .literal) (width_loop (xs:=xs) 1 keys ρ)).mono (by omega)

theorem length_counted (h : Within P ρ (listTree entryTree xs) i) :
    Within (measureWord P) ρ (num xs.length) (i+Sort.measure xs.length+2) :=
  (Within.app .lam h (Sort.size_run (entry_repr xs) ρ)).mono (by omega)

end Rational
end BitYReconstruct
#print axioms BitYReconstruct.Rational.group_bounds
