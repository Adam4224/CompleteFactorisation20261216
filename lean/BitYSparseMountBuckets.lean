module

public import BitYSparseMountForward
public import BitYSparseDot

@[expose] public section

/-! Counted construction of the mounted sparse matrix. -/
namespace BitYSparseMount
open BitXCode BitYCost BitYSparseCode
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {α : Type} {m n i j w : ℕ} {x y ρ p q : T}

open SparseSupportTranspose (Table spread add columns)
open BitSparseIndexed (tabulate)
def putBody : T :=
  let next := T.app .self (.mk (.fst .arg) (.mk (.snd (.fst (.snd .arg))) (.snd (.snd .arg))))
  .branch (.fst (.snd .arg)) (.snd (.snd .arg))
    (.branch (eq (.fst (.fst (.snd .arg))) (.snd (.fst .arg))) next
      (.mk (.fst (.fst .arg)) next))

def perEdge (n : ℕ) := 76*n.size+160

theorem put_run (i : Fin m) (j : Fin n) (js : List (Fin n))
    (acc : Table n (List (Fin m))) (ρ : T) :
    Within putBody (push (.pair (.pair (num i.val) (num j.val))
      (.pair (numList js) (numList (acc.get j)))) putBody ρ)
      (numList ((spread i js acc).get j)) (js.length*perEdge n+10) := by
  induction js with
  | nil => exact (Within.no Within.arg.right.left Within.arg.right.right).mono (by simp)
  | cons a js ih =>
    let arg := T.pair (.pair (num i.val) (num j.val))
      (.pair (.pair (num a.val) (numList js)) (numList (acc.get j)))
    let e := push arg putBody ρ
    have u : Within .arg e arg 2 := .arg
    have test := eq_run u.right.left.left u.left.right
      ((min_le_left _ _).trans (Nat.size_le_size a.isLt.le))
    have next := Within.app Within.self (u.left.mk (u.right.left.right.mk u.right.right)) ih
    change Within _ _ (numList ((add i a (spread i js acc)).get j)) _
    rw [add,Table.set_get,List.length_cons,Nat.succ_mul]
    by_cases h : a=j
    · subst a
      rw [ite_eq_left rfl]
      rw [decide_eq_true rfl] at test
      apply (u.right.left.yes (test.yes (u.left.left.mk next))).mono
      unfold perEdge
      omega
    · rw [ite_eq_right h]
      rw [decide_eq_false (show a.val≠j.val from fun e=>h (Fin.ext e))] at test
      apply (u.right.left.yes (test.no next)).mono
      unfold perEdge
      omega

def bucketBody : T :=
  let rows := T.snd (.snd .arg)
  let is := T.fst (.snd .arg)
  let next := T.app .self (.mk (.fst .arg) (.mk (.snd is) (.snd rows)))
  .branch is (.literal .nil)
    (.app (.lam putBody) (.mk (.mk (.fst is) (.fst .arg)) (.mk (.fst rows) next)))

def buckets (rs : Fin m→List (Fin n)) (is : List (Fin m)) :=
  is.foldr (fun i acc=>spread i (rs i) acc) (Table.fill n [])

theorem bucket_run (rs : Fin m→List (Fin n)) (j : Fin n)
    (is : List (Fin m)) (h : RL (RF m) is x) (ρ : T) :
    Within bucketBody (push (.pair (num j.val) (.pair x (vec numList (is.map rs)))) bucketBody ρ)
      (numList ((buckets rs is).get j))
      ((is.map rs).flatten.length*perEdge n+is.length*56+7) := by
  induction is generalizing x with
  | nil =>
    change x=.nil at h
    subst x
    rw [show buckets rs []=Table.fill n [] from rfl,Table.fill_get]
    exact (Within.no Within.arg.right.left Within.literal).mono (by simp)
  | cons i is ih =>
    obtain ⟨a,t,rfl,ha,ht⟩ := h
    change a=num i.val at ha
    subst a
    let arg := T.pair (num j.val) (.pair (.pair (num i.val) t)
      (.pair (numList (rs i)) (vec numList (is.map rs))))
    let e := push arg bucketBody ρ
    have u : Within .arg e arg 2 := .arg
    have tail := Within.app Within.self (u.left.mk (u.right.left.right.mk u.right.right.right)) (ih ht)
    have v := (u.right.left.left.mk u.left).mk (u.right.right.left.mk tail)
    apply (u.right.left.yes (Within.app .lam v (put_run i j (rs i) (buckets rs is) e))).mono
    rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.succ_mul]
    omega

theorem eta (v : Table n α) : tabulate v.get=v := by
  have inj : Function.Injective (Table.data (n:=n) (V:=α)) := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ (e : x=y)
    subst y
    rfl
  apply inj
  ext i h1 h2
  · rw [Table.exactSize,Table.exactSize]
  · simp [tabulate,Table.get]

end BitYSparseMount
set_option linter.hashCommand false in
#print axioms BitYSparseMount.bucket_run
