module

public import BitYSparseOrder

@[expose] public section

/-! Counted construction of the mounted sparse matrix. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {α : Type} {m n i j w : ℕ} {x y ρ p q : T}

open SparseOrderedColumns
def atBody : T :=
  .branch (eq (.fst .arg) (.fst (.snd .arg)))
    (inc (.app .self (.mk (.fst .arg) (.snd (.snd .arg))))) (lit 0)

def per (B w : ℕ) := tick B+76*w+160

variable (code : α→ℕ) {B : ℕ}
theorem at_run (xs : List α) (ok : xs.Pairwise (fun a b=>code a<code b))
    (i : Fin xs.length) (h : (code (xs.get i)).size≤w) (len : xs.length≤B) (ρ : T) :
    Within atBody (push (.pair (num (code (xs.get i))) (data code xs)) atBody ρ)
      (num i.val) (xs.length*per B w) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    let e := push (.pair (num (code ((a::xs).get i))) (.pair (num (code a)) (data code xs))) atBody ρ
    have u : Within .arg e (.pair (num (code ((a::xs).get i))) (.pair (num (code a)) (data code xs))) 2 := .arg
    have z := eq_run u.left u.right.left ((min_le_left _ _).trans h)
    conv => arg 4; rw [List.length_cons,Nat.succ_mul]
    unfold per
    rcases i with ⟨_|j,hj⟩
    · rw [decide_eq_true (show code ((a::xs).get ⟨0,hj⟩)=code a from rfl)] at z
      apply (z.yes Within.literal).mono
      omega
    · let k : Fin xs.length := ⟨j,by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj⟩
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp ok
      have ne := (first _ (List.get_mem xs k)).ne'
      have ne' : code ((a::xs).get ⟨j+1,hj⟩)≠code a := ne
      rw [decide_eq_false ne'] at z
      have v := ih rest k h (by simp at len; omega)
      unfold per at v
      have r := Within.app Within.self (u.left.mk u.right.right) v
      apply (z.no (inc_eval r (show k.val+1≤B from (show k.val+1≤(a::xs).length from hj.le).trans len))).mono
      omega

def locate (xs : List α) (x : α) :=
  lookup (fun i : Fin xs.length=>code (xs.get i)) (code x)

def number (xs : List α) (ys : List α) := ys.filterMap (locate code xs)

def numList {c : ℕ} := data (Fin.val (n:=c))
def forwardBody : T :=
  .branch (.fst .arg) (.literal .nil)
    (.mk (.app (.lam atBody) (.mk (.fst (.fst .arg)) (.snd .arg)))
      (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))

theorem forward_run (xs : List α) (ok : xs.Pairwise (fun a b=>code a<code b))
    (len : xs.length≤B) (ys : List α) (h : ∀ y∈ys, y∈xs ∧ (code y).size≤w) (ρ : T) :
    Within forwardBody (push (.pair (data code ys) (data code xs)) forwardBody ρ)
      (numList (number code xs ys)) (ys.length*(B*per B w+32)+6) ∧
      (number code xs ys).length=ys.length := by
  induction ys with
  | nil =>
    constructor
    · apply (Within.no Within.arg.left Within.literal).mono
      simp
    · rfl
  | cons a ys ih =>
    obtain ⟨mem,bound⟩ := h a List.mem_cons_self
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    have hit : locate code xs (xs.get i) = some i :=
      lookup_exact _ (fun j k jk=>List.pairwise_iff_get.mp ok j k jk) i
    obtain ⟨next,len'⟩ := ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    let t := (num (code (xs.get i)))
    let e := push (.pair (.pair t (data code ys)) (data code xs)) forwardBody ρ
    have u : Within .arg e (.pair (.pair t (data code ys)) (data code xs)) 2 := .arg
    have one := at_run code xs ok i bound len e
    have value := Within.app Within.lam (u.left.left.mk u.right) one
    unfold number at *
    simp only [List.filterMap_cons,hit,List.length_cons,Nat.succ_mul,len',and_true]
    apply (u.left.yes (value.mk (Within.app .self (u.left.right.mk u.right) next))).mono
    have := Nat.mul_le_mul_right (per B w) len
    omega

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.forward_run
