module

public import BitYFlagToggle
public import BitYFlagEmit

@[expose] public section

/-! The row reducer works on the actual tape emitted by BitYFlag.emitted.
Its quadratic term is in the length of one short row. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open SparseParityRuns
open BitYProbeCount (packList)
open BitYSparseCode (push bits_cases)
open BitYSparseMount (lt lt_run data unit vec)
variable {α : Type} {w : ℕ} (code : α→ℕ)

def toggleBody : T :=
  let a := T.fst .arg
  let l := T.snd .arg
  let b := T.fst l
  .branch l .arg (.branch (lt a b)
    (.branch (lt b a) (.snd l) (.mk b (.app .self (.mk a (.snd l))))) .arg)

theorem insert_run (a : α) (h : (code a).size≤w) (xs : List α) (ρ : T) :
    Within toggleBody (push (.pair (num (code a)) (data code xs)) toggleBody ρ)
      (data code (toggle code a xs)) (xs.length*unit w+8) := by
  induction xs with
  | nil => exact (Within.no Within.arg.right Within.arg).mono (by simp)
  | cons b bs ih =>
    let e := push (.pair (num (code a)) (.pair (num (code b)) (data code bs))) toggleBody ρ
    have va : Within (.fst .arg) e (num (code a)) 3 := Within.arg.left
    have vl : Within (.snd .arg) e (.pair (num (code b)) (data code bs)) 3 := Within.arg.right
    have u := lt_run va vl.left ((min_le_left _ _).trans h)
    have v := lt_run vl.left va ((min_le_right _ _).trans h)
    rw [toggle,List.length_cons,Nat.succ_mul]
    unfold unit at *
    split
    · rename_i l
      rw [decide_eq_true l] at u
      exact (vl.yes (u.yes Within.arg)).mono (by omega)
    · rename_i l
      rw [decide_eq_false l] at u
      split
      · rename_i k
        rw [decide_eq_true k] at v
        have z := Within.app Within.self (va.mk vl.right) ih
        exact (vl.yes (u.no (v.yes (vl.left.mk z)))).mono (by omega)
      · rename_i k
        rw [decide_eq_false k] at v
        exact (vl.yes (u.no (v.no vl.right))).mono (by omega)


def pack (xs : List (Entry α)) := packList (xs.map fun p=>entry (code p.1) p.2)

def reduceBody : T :=
  let tail := T.app .self (.snd .arg)
  .branch .arg .arg (.branch (.snd (.fst .arg)) tail
    (.app (.lam toggleBody) (.mk (.fst (.fst .arg)) tail)))

def reduceCost (s b : ℕ) := s*(s*unit b+55)+6

theorem reduce_run (inj : Function.Injective code) (xs : List (Entry α))
    (h : ∀ p∈xs,(code p.1).size≤w) (ρ : T) :
    Within reduceBody (push (pack code xs) reduceBody ρ) (data code (flags code xs))
      (reduceCost xs.length w) := by
  have run (ys : List (Entry α)) (le : ys.length≤xs.length) (ok : ∀ p∈ys,(code p.1).size≤w) :
      Within reduceBody (push (pack code ys) reduceBody ρ) (data code (flags code ys))
        (ys.length*(xs.length*unit w+55)+6) := by
    induction ys with
    | nil =>
      simp only [flags,List.mergeSort_nil,combine,List.filter_nil,List.map_nil]
      exact (Within.no Within.arg Within.arg).mono (by simp)
    | cons p ys ih =>
      rcases p with ⟨a,v⟩
      have len : (flags code ys).length≤xs.length :=
        (reduced_size code inj ys).trans (by simp at le; omega)
      have step := ih (by simp at le; omega) (fun b hb=>ok b (List.mem_cons_of_mem _ hb))
      let e := push (.pair (entry (code a) v) (pack code ys)) reduceBody ρ
      have u : Within .arg e (.pair (.pair (num (code a)) (residue 2 v)) (pack code ys)) 2 := .arg
      have ins := insert_run code a (ok (a,v) List.mem_cons_self) (flags code ys) e
      rw [reduced code inj,List.length_cons,Nat.succ_mul]
      have t := Within.app Within.self u.right step
      have z := u.left.right
      rcases bits_cases v with rfl|rfl
      · rw [ite_eq_left rfl]
        exact (u.yes (z.no t)).mono (by omega)
      · rw [ite_eq_right one_ne_zero]
        exact (u.yes (z.yes (Within.app .lam (u.left.left.mk t) ins))).mono
          (by have := Nat.mul_le_mul_right (unit w) len; omega)
  exact run xs le_rfl h

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.reduce_run
