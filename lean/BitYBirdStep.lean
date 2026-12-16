module

public import BitYBirdSum

@[expose] public section

/-!
The term callback captures the input closure and a single packed
previous square. Four entries are read on an active term. The next
matrix is tabulated before the following stage can request its entries.
-/
namespace BitYBird
open BitXCode BitXHeap.Tree BitXDet BitYCost
variable {n W K : ℕ} {A X : Square n} {i j : Fin n} {f x ρ : T}

def termBody : T :=
  let t := T.arg
  let j := index 1
  let i := index 2
  let a := T.fst (.snd (index 3))
  let b := T.snd (.snd (index 3))
  let prod (r s : T) := T.app (.app intMulCode (get (get b r) t)) (.app (.app a s) j)
  .branch (.app (.app ltCode i) t) (.literal (integer 0))
    (.app (.app intSubCode (prod i t)) (prod t i))

def entryBody : T := total (.fst (index 2)) (.lam termBody)
def stepCode : T := .lam (.lam entryBody)

def termPrice (n W K : ℕ) :=
  2 * (44*n+62 + (22+2*K) + BitYArithmetic.intMulCost W W) +
    136*(2*W+2*W) + 168 + (45 + 38*n) + 1

def stepPrice (n W K : ℕ) := 8 + totalPrice n (2*W+1) (termPrice n W K)

private theorem product {a b : ℤ} {p q : ℕ} {u v : T}
    (ea : Within u ρ (integer a) p) (eb : Within v ρ (integer b) q)
    (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
    Within (.app (.app intMulCode u) v) ρ (integer (a*b))
      (p+q+BitYArithmetic.intMulCost W W) := by
  obtain ⟨i,hi,ei⟩ := ea
  obtain ⟨j,hj,ej⟩ := eb
  obtain ⟨k,hk,ek⟩ := BitYArithmetic.intMul_counted ei ej
  refine ⟨k,hk.trans ?_,ek⟩
  unfold BitYArithmetic.intMulCost
  gcongr

def entryFrame (n : ℕ) (f x cap : T) (i j : Fin n) :=
  T.pair (num j.val) (.pair entryBody
    (.pair (num i.val) (.pair (.lam entryBody) (.pair (.pair (num n) (.pair f x)) cap))))

theorem term_counted (h : Reader A f K) (hx : Packed X x)
    (wa : Width A W) (wx : Width X W) (cap : T) (i j t : Fin n) :
    Within termBody (.pair (num t.val) (.pair termBody (entryFrame n f x cap i j)))
      (integer (term A X i j t)) (termPrice n W K) := by
  let env := T.pair (num t.val) (.pair termBody (entryFrame n f x cap i j))
  have et : Counted .arg env (num t.val) 2 := .fst .env
  have ei := BitYTrie.frame_counted 2 (num i.val) (ρ:=env) rfl
  have ej := BitYTrie.frame_counted 1 (num j.val) (ρ:=env) rfl
  obtain ⟨d,hd,test⟩ := BitYArithmetic.lt_counted ei et
  have it : i.val.size ≤ n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans i.isLt.le
  unfold termPrice term
  by_cases active : i < t
  · rw [ite_eq_left active]
    rw [decide_eq_true (show i.val < t.val from active)] at test
    have pair := (exact_cost (BitYTrie.frame_counted 3
      (.pair (num n) (.pair f x)) (ρ:=env) rfl)).right
    have atj := h.read (i:=t) (j:=j) pair.left (exact_cost et) (exact_cost ej)
    have aij := h.read (i:=i) (j:=j) pair.left (exact_cost ei) (exact_cost ej)
    have xit := hx.read (i:=i) (j:=t) pair.right (exact_cost ei) (exact_cost et)
    have xtt := hx.read (i:=t) (j:=t) pair.right (exact_cost et) (exact_cost et)
    obtain ⟨a,ha,ea⟩ := product xit atj (wx i t) (wa t j)
    obtain ⟨b,hb,eb⟩ := product xtt aij (wx t t) (wa i j)
    have h1 := (int_size_mul (X i t) (A t j)).trans (Nat.add_le_add (wx i t) (wa t j))
    have h2 := (int_size_mul (X t t) (A i j)).trans (Nat.add_le_add (wx t t) (wa i j))
    obtain ⟨c,hc,ec⟩ := BitYArithmetic.intSub_counted ea eb
    exact ⟨_,by omega,.yes test ec⟩
  · rw [ite_eq_right active]
    rw [decide_eq_false (show ¬ i.val < t.val from active)] at test
    exact ⟨_,by omega,.no test .literal⟩

theorem step_reader (h : Reader A f K) (hx : Packed X x)
    (wa : Width A W) (wx : Width X W) (cap : T) :
    Reader (BitYDet.step A X)
      (.pair (.lam entryBody) (.pair (.pair (num n) (.pair f x)) cap))
      (stepPrice n W K) := by
  intro i
  refine ⟨.pair entryBody (.pair (num i.val)
    (.pair (.lam entryBody) (.pair (.pair (num n) (.pair f x)) cap))),
    Call.body (Within.lam.mono (by unfold stepPrice; omega)),?_⟩
  intro j
  apply Call.body
  rw [←sum_step]
  have context := exact_cost (BitYTrie.frame_counted 2 (.pair (num n) (.pair f x))
    (ρ := entryFrame n f x cap i j) rfl)
  exact total_counted context.left .lam
    (fun t => Call.body (term_counted h hx wa wx cap i j t))
    (term_width wa wx i j)

end BitYBird

set_option linter.hashCommand false in
#print axioms BitYBird.step_reader
