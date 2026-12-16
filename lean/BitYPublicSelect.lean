module

public import BitYPublicData
public import BitXCodeListSort
public import BitXCodeListOps
public import BitXCodeInt

@[expose] public section

/-! Build the exact distinct ordered child labels with a strict list
filter. Each reached arm recurses once. Keep the original merge sort,
strict duplicate scan, numerical predicate, and list representation. -/
noncomputable section
namespace BitYPublic.Select
open BitXCode
open BitXCode (index)
open BitPrivateChildrenInput (needed childList)
open SmallPart (Factors)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
variable {base q : ℕ} {bad : ℤ} {fs zs : Factors} {a b c d e f p x y t ρ : T}

abbrev Need := Arrow RI fun _ => Arrow (RL RPair) fun _ => Arrow RN fun _ => RB
abbrev Rule := Arrow RN fun _ => Arrow RI fun _ => Arrow (RL RPair) fun _ => RL RN

def keep (base : ℕ) (bad : ℤ) (fs : Factors) (q : ℕ) := decide (base<q) && needed bad fs q

def test (p : T) : T :=
  let q := T.fst (.fst .arg)
  .branch (.app (.app ltCode (index 3)) q) (.literal .nil)
    (.app (.app (.app p (index 2)) (index 1)) q)

def loop (p : T) : T :=
  let tail := T.app .self (.snd .arg)
  .branch .arg (.literal .nil) (.branch (test p) tail (.mk (.fst (.fst .arg)) tail))

def leq := T.lam (.lam (.app (.app leCode (index 1)) (index 0)))
def inner (p : T) := T.app (.lam (loop p)) .arg
def order (p : T) := T.app (.app sortListCode (inner p)) leq
def body (p : T) := T.app (.app destutterCode ltCode) (order p)
def code (p : T) := T.lam (.lam (.lam (body p)))
def env (p : T) (base : ℕ) (bad : ℤ) (x ρ : T) :=
  T.pair x (.pair (body p) (.pair (integer bad)
    (.pair (.lam (body p)) (.pair (num base) (.pair (.lam (.lam (body p))) ρ)))))

def work (p : T) (base : ℕ) (bad : ℤ) (x ρ y : T) :=
  T.pair y (.pair (loop p) (env p base bad x ρ))

theorem test_ok (rule : ∀ ρ, Realizes Need needed p ρ) (hx : RL RPair fs x)
    (base q n : ℕ) (bad : ℤ) (ρ t : T) :
    Eval (test p) (work p base bad x ρ (.pair (.pair (num q) (num n)) t))
      (.bit (keep base bad fs q)) := by
  let e := work p base bad x ρ (.pair (.pair (num q) (num n)) t)
  have hq : Eval (.fst (.fst .arg)) e (num q) := Eval.left (Eval.left .arg)
  have lt := lt_eval (lookup_frame 3 (num base) (env:=e) rfl) hq
  unfold keep
  by_cases h : base < q
  · rw [decide_eq_true h] at lt ⊢
    have r := ((rule e).app (a:=bad) ⟨_,lookup_frame 2 (integer bad) rfl,rfl⟩).app
      (a:=fs) ⟨_,lookup_frame 1 x rfl,hx⟩
    obtain ⟨_,ev,rfl⟩ := r.app (a:=q) ⟨_,hq,rfl⟩
    exact .yes lt ev
  · rw [decide_eq_false h] at lt ⊢
    exact .no lt .literal

theorem list_ok (rule : ∀ ρ, Realizes Need needed p ρ) (hx : RL RPair fs x)
    (base : ℕ) (bad : ℤ) (ρ : T) (hy : RL RPair zs y) :
    Realizes (RL RN) ((zs.map Prod.fst).filter (keep base bad fs)) (loop p)
      (work p base bad x ρ y) := by
  induction zs generalizing y with
  | nil =>
    obtain rfl := show y=.nil from hy
    exact ⟨_,.no .arg .literal,rfl⟩
  | cons a zs ih =>
    obtain ⟨q,n⟩ := a
    obtain ⟨_,t,rfl,⟨_,_,rfl,rfl,rfl⟩,ht⟩ := hy
    obtain ⟨z,ez,rz⟩ := ih ht
    have w := test_ok rule hx base q n bad ρ t
    rw [List.map_cons,List.filter_cons]
    change Realizes _ (if keep base bad fs q then q::_ else _) _ _
    cases eq : keep base bad fs q with
    | false =>
      rw [eq] at w
      exact ⟨_,.yes .arg (.no w (.app .self (Eval.right .arg) ez)),rz⟩
    | true =>
      rw [eq] at w
      exact ⟨_,.yes .arg (.yes w (.mk (Eval.left (Eval.left .arg))
        (.app .self (Eval.right .arg) ez))),_,_,rfl,rfl,rz⟩

theorem realizes (rule : ∀ ρ, Realizes Need needed p ρ) (ρ : T) :
    Realizes Rule childList (code p) ρ := by
  apply Realizes.lam
  rintro base _ rfl
  apply Realizes.lam
  rintro bad _ rfl
  apply Realizes.lam
  intro fs x hx
  let e := env p base bad x ρ
  obtain ⟨z,hz,rz⟩ := list_ok rule hx base bad ρ hx
  have a : Realizes (RL RN) ((fs.map Prod.fst).filter (keep base bad fs)) (inner p) e :=
    ⟨z,.app .lam .arg hz,rz⟩
  have test : Realizes (RCompare RN) (fun a b => decide (a≤b)) leq e := by
    apply Realizes.lam
    rintro a _ rfl
    apply Realizes.lam
    rintro b _ rfl
    exact ⟨_,le_eval (lookup_frame 1 (num a) rfl) (lookup_frame 0 (num b) rfl),rfl⟩
  have sorted := ((list_mergeSort RN e).app a).app test
  exact ((list_destutter RN (· < ·) e).app (nat_decLt e)).app sorted

end BitYPublic.Select
#print axioms BitYPublic.Select.realizes
