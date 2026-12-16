module

public import BitYSparseAdvance
public import BitSparsePaidKrylov

@[expose] public section

/-! Counted dot-product traversal. Intermediate products and partial
sums are shared between value production and price computation. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidKrylov (dot dotList dotBudget)
open BitSparsePaidFold (mul)
variable {a b : Vector m w} {B : ℕ}

def finList (n : T) : T := .app (.app BitYTrie.listOfFnCode n) (.lam .arg)
def finCost (m : ℕ) := m*2+m*(15*m.size+40)+23

theorem fin_list {p : T} {i : ℕ} (em : Within p ρ (num m) i) :
    ∃ t,Within (finList p) ρ t (i+finCost m) ∧ RL (RF m) (List.finRange m) t := by
  have each : BitYTrie.Tabulated (RF m) id (.pair .arg ρ) (fun _=>2) :=
    fun l=>⟨_,.arg,ρ,2,rfl,.fst .env,rfl,le_rfl⟩
  obtain ⟨u,c,ec,hu,le⟩ := BitYTrie.generate_call each BitYTrie.generateCall
    (.pair (.lam BitYTrie.generateCall) ρ)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at le
  rw [List.ofFn_id] at hu
  exact ⟨u,((Within.lam.app em .lam).app .lam (exact_cost ec)).mono (by unfold finCost; omega),hu⟩

def fee (p : T) : T := .fst (.snd p)
def addFee (w : T) : T := times (lit 8) (inc w)

theorem fee_eval {p : T} {i : ℕ} (ew : Within p ρ (num w) i) (ok : 8*(w+1)≤B) :
    Within (addFee p) ρ (num (8*(w+1))) (i+3*tick B) := by
  have u := inc_eval ew (show w+1≤B by omega)
  have := Nat.size_le_size (show w+1≤B by omega)
  apply (times_eval (Within.literal (y:=num 8)) u).mono
  rw [show Nat.size 8=4 by decide]
  unfold tick
  omega

theorem dot_empty (hf : f.length≤w+1) (a b : Vector m w) :
    (dotList f hf a b []).work=w+1 := by
  rw [dotList]
  exact work_mpr _ (BitSparsePaidFold.charge (BitSparseCorePrice.pack (w:=w) 0) (w+1)) rfl (by simp)

theorem dot_next (hf : f.length≤w+1) (a b : Vector m w) (l : Fin m) (xs : List (Fin m)) :
    (dotList f hf a b (l::xs)).work=
    (mul f hf (a.get l) (b.get l)).work+(dotList f hf a b xs).work+8*(w+1)+6 := rfl

def dotOut : T :=
  receipt (addPacked (.fst (.fst (.fst (index 2)))) (.fst .arg) (.fst (index 1)))
    (plus (plus (plus (fee .arg) (fee (index 1))) (addFee (.fst (.fst (.fst (index 2))))))
      (lit 6))
def dotNext : T :=
  .app (.lam dotOut)
    (productCode (.fst (.fst (.fst (index 1)))) (.snd (.fst (.fst (index 1))))
      (get (.fst (.snd (.fst (index 1)))) (.fst (.snd (index 1))))
      (get (.snd (.snd (.fst (index 1)))) (.fst (.snd (index 1)))))
def dotBody : T :=
  .branch (.snd .arg)
    (receipt (zeroPacked (.fst (.fst (.fst .arg)))) (inc (.fst (.fst (.fst .arg)))))
    (.app (.lam dotNext) (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))

def dotStep (m w B : ℕ) := 44*m.size+productCost w+packCost w+7*tick B+180
def dotWant (f : Word) (a b : Vector m w) (xs : List (Fin m)) :=
  BitSparseCorePrice.sum (xs.map (fun l=>BitSparseCorePrice.product f (a.get l) (b.get l)))

theorem dot_body {xs : List (Fin m)} (hf : f.length≤w+1)
    (h : RW f x) (ha : RVector m w a y) (hb : RVector m w b z) (hl : RL (RF m) xs t)
    (ok : (dotList f hf a b xs).work≤B) (ρ : T) :
    ∃ r,Within dotBody (push (.pair (.pair (.pair (num w) x) (.pair y z)) t) dotBody ρ)
      (paid r (dotList f hf a b xs).work) ((xs.length+1)*dotStep m w B) ∧
      RPacked w (dotWant f a b xs) r := by
  let cap := T.pair (.pair (num w) x) (.pair y z)
  induction xs generalizing t with
  | nil =>
    change t=.nil at hl
    subst t
    rw [dot_empty] at ok ⊢
    let env := push (.pair cap .nil) dotBody ρ
    have width : Within (.fst (.fst (.fst .arg))) env (num w) 5 := Within.arg.left.left.left
    obtain ⟨r,er,hr⟩ := zero_packed width
    refine ⟨_,(Within.arg.right.no (paid_eval er (inc_eval width ok))).mono ?_,hr⟩
    rw [List.length_nil,zero_add,one_mul]
    unfold dotStep
    omega
  | cons l xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hl
    change u=num l.val at hu
    subst u
    rw [dot_next] at ok ⊢
    let M := (mul f hf (a.get l) (b.get l)).work
    let D := (dotList f hf a b xs).work
    change M+D+8*(w+1)+6≤B at ok
    obtain ⟨p,ep,hp⟩ := ih ht (show D≤B by omega)
    let args := T.pair cap (.pair (num l.val) t)
    let env := push args dotBody ρ
    have recd := (Within.self (x:=args)).app (Within.arg.left.mk Within.arg.right.right) ep
    let sub := push (paid p D) dotNext env
    have pair := idx 1 args (env:=sub) rfl
    obtain ⟨v,ev,hv⟩ := get_eval ha pair.left.right.left l pair.right.left
    obtain ⟨s,es,hs⟩ := get_eval hb pair.left.right.right l pair.right.left
    obtain ⟨q,eq,hq⟩ := product_counted hf h hv hs pair.left.left.left pair.left.left.right ev es
    let out := push (paid q M) dotOut sub
    have width := (idx 2 args (env:=out) rfl).left.left.left
    have prev := idx 1 (paid p D) (env:=out) rfl
    obtain ⟨r,er,hr⟩ := add_packed hq hp width Within.arg.left prev.left
    have price := fee_eval width (show 8*(w+1)≤B by omega)
    have md := plusB Within.arg.right.left prev.right.left (show M+D≤B by omega)
    have step := plusB md price (show M+D+8*(w+1)≤B by omega)
    have bill := plusB step .literal ok
    refine ⟨_,(Within.arg.right.yes (Within.lam.app recd
      (Within.lam.app eq (paid_eval er bill)))).mono ?_,hr⟩
    rw [List.length_cons,Nat.succ_mul (xs.length+1) (dotStep m w B)]
    unfold dotStep
    omega

def dotCode (m w f a b : T) := walk dotBody (.mk (.mk w f) (.mk a b)) (finList m)
def dotCost (m w : ℕ) := (m+1)*dotStep m w (dotBudget m w)+finCost m+6

theorem dot_counted {p q r u v : T} {i j k l g : ℕ}
    (hf : f.length≤w+1) (h : RW f x) (ha : RVector m w a y) (hb : RVector m w b z)
    (em : Within p ρ (num m) i) (ew : Within q ρ (num w) j) (ef : Within r ρ x k)
    (ea : Within u ρ y l) (eb : Within v ρ z g) :
    ∃ t,Within (dotCode p q r u v) ρ (paid t (dot f hf a b).work)
      (i+j+k+l+g+dotCost m w) ∧ RPacked w (BitSparseCorePrice.dot f a b) t := by
  obtain ⟨s,es,hs⟩ := fin_list em
  obtain ⟨t,et,ht⟩ := dot_body hf h ha hb hs (dot f hf a b).fits ρ
  conv at et => arg 4; rw [List.length_finRange]
  exact ⟨_,(Within.lam.app (((ew.mk ef).mk (ea.mk eb)).mk es) et).mono
    (by unfold dotCost; omega),ht⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.dot_counted
