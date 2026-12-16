module

public import BitYBirdTable

@[expose] public section

/-! A triangular row update as one finite sum. The intermediate
sums grow by at most one digit per term. The callback is run once
for each index of the row. -/
namespace BitYBird
open BitXCode BitXHeap.Tree BitXDet BitYCost
variable {n W K : ℕ} {A X : Square n} {i j : Fin n}

def term (A X : Square n) (i j t : Fin n) : ℤ :=
  if i < t then X i t * A t j - X t t * A i j else 0

theorem sum_step (A X : Square n) (i j : Fin n) :
    ∑ t, term A X i j t = BitYDet.step A X i j := by
  unfold term BitYDet.step
  rw [←Finset.sum_filter,Finset.sum_sub_distrib,neg_mul,Finset.sum_mul]
  ring

theorem int_size_add (a b : ℤ) :
    (a+b).natAbs.size ≤ max a.natAbs.size b.natAbs.size+1 :=
  (Nat.size_le_size (Int.natAbs_add_le a b)).trans (BitYArithmetic.size_add _ _)

theorem int_size_mul (a b : ℤ) : (a*b).natAbs.size ≤ a.natAbs.size+b.natAbs.size := by
  rw [Int.natAbs_mul]
  exact BitYArithmetic.size_mul _ _

theorem term_width (ha : Width A W) (hx : Width X W) (i j t : Fin n) :
    (term A X i j t).natAbs.size ≤ 2*W+1 := by
  unfold term
  split
  · rw [sub_eq_add_neg]
    apply (int_size_add _ _).trans
    rw [Int.natAbs_neg]
    have h1 := (int_size_mul (X i t) (A t j)).trans (Nat.add_le_add (hx i t) (ha t j))
    have h2 := (int_size_mul (X t t) (A i j)).trans (Nat.add_le_add (hx t t) (ha i j))
    omega
  · simp

def sumBody : T :=
  .branch .arg (.literal (integer 0))
    (.app (.app intAddCode (.fst .arg)) (.app .self (.snd .arg)))

def sumStep (n W : ℕ) := 121*(W+(W+n))+137

theorem sum_counted {xs : List ℤ} {x : T} (h : RL RI xs x) (bound : xs.length ≤ n)
    (width : ∀ a ∈ xs, a.natAbs.size ≤ W) (cap : T) :
    Within sumBody (.pair x (.pair sumBody cap)) (integer xs.sum) (xs.length*sumStep n W+4) ∧
      xs.sum.natAbs.size ≤ W+xs.length := by
  induction xs generalizing x with
  | nil =>
    change x = .nil at h
    subst x
    exact ⟨⟨_,by simp,.no (.fst .env) .literal⟩,by simp⟩
  | cons a xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := h
    change u = integer a at hu
    subst u
    have ha := width a List.mem_cons_self
    rw [List.length_cons] at bound
    obtain ⟨⟨c,hc,ec⟩,hw⟩ := ih ht (by omega)
      (fun b hb => width b (List.mem_cons_of_mem _ hb))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    refine ⟨?_,(int_size_add _ _).trans (by omega)⟩
    let env := T.pair (.pair (integer a) t) (.pair sumBody cap)
    have head : Counted (.fst .arg) env (integer a) 3 := .fst (.fst .env)
    obtain ⟨d,hd,ed⟩ := BitYArithmetic.intAdd_counted head
      (Counted.app (.snd .env) (.snd (.fst .env)) ec)
    unfold sumStep at *
    exact ⟨_,by omega,.yes (.fst .env) ed⟩

def total (len callback : T) : T :=
  .app (.lam sumBody) (.app (.app BitYTrie.listOfFnCode len) callback)

def totalPrice (n W K : ℕ) :=
  n*K + n*(15*n+40) + n*sumStep n W + 25

theorem total_counted {f : Fin n → ℤ} {fn a b ρ : T} {p q : ℕ}
    (len : Within a ρ (num n) p) (callback : Within b ρ fn q)
    (work : ∀ t : Fin n, Call fn (num t.val) (integer (f t)) K)
    (width : ∀ t, (f t).natAbs.size ≤ W) :
    Within (total a b) ρ (integer (∑ t, f t)) (p+q+totalPrice n W K) := by
  have cb : BitYTrie.Tabulated RI f fn (fun _ => K) := by
    intro t
    obtain ⟨body,cap,e,c,hc,ec⟩ := work t
    exact ⟨_,body,cap,c,e,ec,rfl,hc⟩
  obtain ⟨x,c,ec,hx,hc⟩ := BitYTrie.generate_call cb BitYTrie.generateCall
    (.pair (.lam BitYTrie.generateCall) ρ)
  have build := Within.app (Within.app .lam len .lam) callback (exact_cost ec)
  have xw : ∀ v ∈ List.ofFn f, v.natAbs.size ≤ W := by
    intro v hv
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
    exact hi ▸ width i
  obtain ⟨sum,_⟩ := sum_counted hx (le_of_eq List.length_ofFn) xw ρ
  rw [List.length_ofFn,List.sum_ofFn] at sum
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hc
  have h : n*(15*n.size+40) ≤ n*(15*n+40) := by
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    gcongr
  unfold totalPrice
  exact (Within.app .lam build sum).mono (by omega)

end BitYBird

set_option linter.hashCommand false in
#print axioms BitYBird.total_counted
