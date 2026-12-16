module

public import BitYCost
public import BitYArithmeticPow
public import BitXCodeFinsetRange
public import BitXCodeListSearch

@[expose] public section

/-! Count the actual tree range and first-result search used during
preliminary preparation. Allocation of the decided finite range may
precede the search, so the charge includes the entire list. -/
namespace BitYPre

open BitXCode BitXHeap.Tree BitYCost

def rangeCost (n : ℕ) : ℕ := n*(30*n.size+36)+7

theorem range_body (ρ : T) (n : ℕ) (xs : List ℕ) :
    Within rangeBody (.pair (.pair (num n) (nums xs)) (.pair rangeBody ρ))
      (nums (List.range n ++ xs)) (rangeCost n) := by
  induction n generalizing xs with
  | zero =>
    simp only [num_zero,List.range_zero,List.nil_append]
    exact (Within.no Within.arg.left Within.arg.right).mono (by decide)
  | succ n ih =>
    rw [List.range_succ,List.append_assoc,List.singleton_append]
    let ρ' := T.pair (.pair (num (n+1)) (nums xs)) (.pair rangeBody ρ)
    have a : Counted (.fst .arg) ρ' (num (n+1)) 3 := .fst (.fst .env)
    have dec : Within (.app predCode (.fst .arg)) ρ' (num n) (15*(n+1).size+9) := by
      simpa only [Within,BitYArithmetic.Within,Nat.add_sub_cancel,
        show 3 + 15*(n+1).size+6 = 15*(n+1).size+9 by omega] using
        BitYArithmetic.pred_counted a
    have run := Within.positive (a := .snd .arg) (exact_cost a) (Nat.succ_pos n)
      (Within.app Within.self (Within.mk dec (Within.mk dec Within.arg.right)) (ih (n::xs)))
    have size := Nat.size_le_size (Nat.le_succ n)
    change n.size ≤ (n+1).size at size
    have mono := Nat.mul_le_mul_left n (show 30*n.size+36 ≤ 30*(n+1).size+36 by omega)
    exact run.mono (by unfold rangeCost; rw [Nat.add_mul n 1,one_mul]; omega)

theorem range_counted {p ρ : T} {n cost : ℕ} (arg : Within p ρ (num n) cost) :
    Within (.app rangeCode p) ρ (nums (List.range n)) (cost+rangeCost n+8) := by
  have body := range_body (.pair (num n) (.pair (.app (.lam rangeBody) (.mk .arg (.literal .nil))) ρ)) n []
  rw [List.append_nil] at body
  exact (Within.app Within.lam arg (Within.app Within.lam (Within.mk Within.arg Within.literal) body)).mono
    (by omega)

def optionTree : Option T → T
  | none => .nil
  | some t => .pair t .nil

theorem findSome_body (f ρ : T) (test : ℕ → Option T) (xs : List ℕ) (width : ℕ)
    (calls : ∀ i ∈ xs, Call f (num i) (optionTree (test i)) width) :
    Within findSomeBody (.pair (nums xs) (.pair findSomeBody (.pair f ρ)))
      (optionTree (xs.findSome? test)) (xs.length*(width+32)+4) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons i xs ih =>
    let frame := T.pair (nums (i::xs)) (.pair findSomeBody (.pair f ρ))
    let rest := T.branch .arg searchNext .arg
    have h := (calls i (List.mem_cons_self)).run (ρ := frame) (Within.outer.left (x := f) (y := ρ))
      (Within.arg.left (x := num i) (y := nums xs))
    change Within (.app (.fst .outer) (.fst .arg)) frame (optionTree (test i)) (4+3+width+1) at h
    rw [List.findSome?]
    cases found : test i with
    | none =>
      rw [found] at h
      have tail := ih (fun j hj => calls j (List.mem_cons_of_mem _ hj))
      have deeper : Within searchNext (.pair .nil (.pair rest frame))
          (optionTree (xs.findSome? test)) (xs.length*(width+32)+14) :=
        (Within.app Within.outer.right Within.outer.left.right tail).mono (by omega)
      have used : Within findSomeBody frame (optionTree (xs.findSome? test))
          (width+xs.length*(width+32)+32) :=
        (Within.yes (a := .literal .nil) Within.arg (Within.app Within.lam h
          (Within.no (b := .arg) Within.arg deeper))).mono (by omega)
      exact used.mono (by simp only [List.length_cons,Nat.add_mul,one_mul]; omega)
    | some v =>
      rw [found] at h
      have used : Within findSomeBody frame (optionTree (some v)) (width+28) :=
        (Within.yes (a := .literal .nil) Within.arg (Within.app Within.lam h
          (Within.yes (a := searchNext) Within.arg Within.arg))).mono (by omega)
      exact used.mono (by simp only [List.length_cons,Nat.add_mul,one_mul]; omega)

theorem findSome_counted {F P ρ f : T} {p q width : ℕ} (test : ℕ → Option T) (xs : List ℕ)
    (fn : Within F ρ f p) (arg : Within P ρ (nums xs) q)
    (calls : ∀ i ∈ xs, Call f (num i) (optionTree (test i)) width) :
    Within (.app (.app (.lam (.lam findSomeBody)) F) P) ρ
      (optionTree (xs.findSome? test)) (p+q+xs.length*(width+32)+8) :=
  by
    have lhs : Within (.app (.lam (.lam findSomeBody)) F) ρ (.pair findSomeBody (.pair f (.pair (.lam findSomeBody) ρ)))
        (1+p+1+1) := Within.app Within.lam fn Within.lam
    have body := findSome_body f (.pair (.lam findSomeBody) ρ) test xs width calls
    exact (Within.app lhs arg body).mono (by omega)

end BitYPre
