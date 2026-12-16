module

public import BitYProbeCountPush

@[expose] public section

/-! A counted ordering pass. The source sort compares a fixed prime
and the lifted root index by Nat.pair. On a prime fiber this is just
the order of the indices. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible BitYPre
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

def valuesTree (a : List ℕ) := a.foldr (fun x t => T.pair (num x) t) T.nil

def insertLoop : T :=
  let here := T.mk .outer .arg
  .branch .arg here (.branch (.app (.app leCode .outer) (.fst .arg))
    (.mk (.fst .arg) (.app .self (.snd .arg))) here)

def sortLoop : T :=
  .branch .arg (.literal .nil)
    (.app (.mk (.literal insertLoop) (.fst .arg)) (.app .self (.snd .arg)))

theorem insert_count (x : ℕ) (a : List ℕ) (W : ℕ) (hx : x.size≤W) :
    Within insertLoop (.pair (valuesTree a) (.pair insertLoop (num x)))
      (valuesTree (a.orderedInsert (· ≤ ·) x)) (a.length*(38*W+80)+10) := by
  induction a with
  | nil =>
    rw [List.orderedInsert_nil]
    exact (Within.no Within.arg (Within.mk Within.outer Within.arg)).mono (by simp)
  | cons y a ih =>
    let env := T.pair (valuesTree (y::a)) (.pair insertLoop (num x))
    have head : Within .arg env (.pair (num y) (valuesTree a)) 2 := .arg
    have candidate : Within .outer env (num x) 3 := .outer
    obtain ⟨_,i,v⟩ := candidate
    obtain ⟨_,j,u⟩ := head.left
    obtain ⟨_,cap,test⟩ := BitYArithmetic.le_counted v u
    rw [List.orderedInsert_cons,List.length_cons,Nat.succ_mul a.length]
    by_cases le : x≤y
    · rw [ite_eq_left le]
      rw [decide_eq_true le] at test
      exact (Within.yes head (Within.yes (exact_cost test) (Within.outer.mk head))).mono (by omega)
    · rw [ite_eq_right le]
      rw [decide_eq_false le] at test
      exact (Within.yes head (Within.no (exact_cost test)
        (head.left.mk (Within.app Within.self head.right ih)))).mono (by omega)

def sortPrice (n W : ℕ) := n*(n*(38*W+80)+35)+4

theorem sort_count (a : List ℕ) (n W : ℕ) (c : T)
    (lim : a.length ≤ n) (bound : ∀ x ∈ a, Nat.size x≤W) :
    Within sortLoop (.pair (valuesTree a) (.pair sortLoop c))
      (valuesTree (a.insertionSort (· ≤ ·))) (a.length*(n*(38*W+80)+35)+4) := by
  induction a with
  | nil =>
    rw [List.insertionSort_nil]
    exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons x a ih =>
    rw [List.insertionSort_cons,List.length_cons,Nat.succ_mul a.length]
    have h : a.length ≤ n := Nat.le_of_succ_le lim
    have old := ih h (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    have ins := insert_count x (a.insertionSort (· ≤ ·)) W (bound x List.mem_cons_self)
    rw [List.length_insertionSort] at ins
    have less := Nat.mul_le_mul_right (38*W+80) h
    have src : Within .arg (.pair (valuesTree (x::a)) (.pair sortLoop c))
        (.pair (num x) (valuesTree a)) 2 := .arg
    exact (Within.yes src (Within.app (Within.literal.mk src.left)
      (Within.app Within.self src.right old) ins)).mono (by omega)

theorem sorted {S : Type} {e : S → T} {w W : S → ℕ} {a : S → List ℕ}
    (src : Fast e w (fun s => valuesTree (a s))) (len : Small w (fun s => (a s).length))
    (small : Small w W) (bound : ∀ s x, x ∈ a s → Nat.size x ≤ W s) :
    Fast e w (fun s => valuesTree ((a s).insertionSort (· ≤ ·))) := by
  obtain ⟨p,_,hp,t⟩ := src
  have fee := (len.mul ((len.mul (((Small.const 38).mul small).add (.const 80))).add
    (.const 35))).add (.const 4)
  exact ⟨.app (.lam sortLoop) p,_,(((Small.const 1).add hp).add fee).add (.const 1),
    fun s c => .app .lam (t s c) (sort_count (a s) _ _ _ le_rfl (bound s))⟩

theorem valTree {p : ℕ} (h : 0<p) (a : List (ZMod p)) :
    denseTree a = valuesTree (a.map ZMod.val) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.map_cons]
    exact congrArg₂ T.pair (residue_pos h x) ih

theorem pair_fixed (x y p : ℕ) : (Nat.pair x p ≤ Nat.pair y p) ↔ x≤y :=
  ⟨fun h => le_of_not_gt (fun t => (Nat.pair_lt_pair_left p t).not_ge h),
    fun h => (StrictMono.monotone (f:=fun z => Nat.pair z p)
      (fun _ _ t => Nat.pair_lt_pair_left p t)) h⟩

end BitYProbeCount
#print axioms BitYProbeCount.sorted
