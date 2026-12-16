module

public import BitYSparsePacked

@[expose] public section

/-! Evaluate a sparse row by recursion over its stored coordinates.
The tail receipt is evaluated once. Each incidence needs a single
vector lookup and a single packed binary addition. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open BitSparsePaidVector (row)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {n w B : ℕ} {ρ x y : T} {v : Vector n w}

theorem work_mpr {α : Type} {x y : α} {a b : ℕ}
    (cast : BitSparsePaidFold.Paid x a=BitSparsePaidFold.Paid y b)
    (r : BitSparsePaidFold.Paid y b) (same : x=y) (eq : a=b) : (Eq.mpr cast r).work=r.work := by
  cases same
  cases eq
  rfl

theorem row_empty (v : Vector n w) : (row v []).work = w+1 := by
  rw [row]
  exact work_mpr _ (BitSparsePaidFold.charge (BitSparseCorePrice.pack 0) (w+1)) rfl (by simp)
theorem row_next (v : Vector n w) (i : Fin n) (xs : List (Fin n)) :
    (row v (i::xs)).work=(row v xs).work+(8*(w+1)+3) := rfl

def lit (n : ℕ) : T := .literal (num n)
def workStep : T :=
  plus (.fst (.snd .arg)) (plus (times (lit 8) (plus (index 3) (lit 1))) (lit 3))
def rowMore : T :=
  receipt (addPacked (index 3) (get (index 2) (.fst (index 1))) (.fst .arg)) workStep
def rowBody : T :=
  .branch .arg
    (receipt (zeroPacked (index 2)) (plus (index 2) (lit 1)))
    (.app (.lam rowMore) (.app .self (.snd .arg)))
def rowCode : T := .lam (.lam (.lam (.lam rowBody)))
def rowEnv (w : ℕ) (x ρ : T) : T :=
  .pair x (.pair (.lam rowBody) (.pair (num w) (.pair (.lam (.lam rowBody)) ρ)))

def rowCost (n w B : ℕ) := packCost w+22*n.size+15*w.size+1024*(B.size+1)

theorem work_eval {m : ℕ} {env : T} (mw : m+(8*(w+1)+3)≤B)
    (ew : Within (index 3) env (num w) 8)
    (em : Within (.fst (.snd .arg)) env (num m) 4) :
    Within workStep env (num (m+(8*(w+1)+3))) (15*w.size+1024*B.size+800) := by
  have unit := plus_eval ew (Within.literal (y:=num 1))
  have mul := times_eval (Within.literal (y:=num 8)) unit
  have step := plus_eval mul (Within.literal (y:=num 3))
  have out := plus_eval em step
  have a := Nat.size_le_size (show w+1≤B by omega)
  have b := Nat.size_le_size (show 8*(w+1)≤B by omega)
  have c := Nat.size_le_size (show 8*(w+1)+3≤B by omega)
  have d := Nat.size_le_size (show m≤B by omega)
  apply out.mono
  rw [show Nat.size 8=4 by decide,show Nat.size 3=2 by decide,show Nat.size 1=1 by decide]
  omega

theorem row_counted (hv : RVector n w v x) {xs : List (Fin n)}
    (hs : RL (RF n) xs y) (room : (row v xs).work≤B) (ρ : T) :
    ∃ z,Within rowBody (.pair y (.pair rowBody (rowEnv w x ρ)))
        (paid z (row v xs).work) ((xs.length+1)*rowCost n w B) ∧
      RPacked w (BitSparseCorePrice.row v xs).1 z := by
  induction xs generalizing y with
  | nil =>
    change y=.nil at hs
    subst y
    let env := T.pair .nil (.pair rowBody (rowEnv w x ρ))
    have ew := idx 2 (num w) (env:=env) rfl
    obtain ⟨z,ev,hz⟩ := zero_packed ew
    have e := paid_eval ev (plus_eval ew (Within.literal (y:=num 1)))
    refine ⟨z,?_,hz⟩
    rw [row_empty,List.length_nil,zero_add,one_mul]
    apply (Within.arg.no e).mono
    rw [show Nat.size 1=1 by decide]
    unfold rowCost
    omega
  | cons i xs ih =>
    obtain ⟨u,t,rfl,hu,ht⟩ := hs
    change u=num i.val at hu
    subst u
    rw [row_next] at room
    obtain ⟨z,ev,hz⟩ := ih ht ((Nat.le_add_right _ _).trans room)
    let env := T.pair (.pair (num i.val) t) (.pair rowBody (rowEnv w x ρ))
    let sub := T.pair (paid z (row v xs).work) (.pair rowMore env)
    have ew := idx 3 (num w) (env:=sub) rfl
    have ex := idx 2 x (env:=sub) rfl
    have ei := idx 1 (.pair (num i.val) t) (env:=sub) rfl
    obtain ⟨a,ea,ha⟩ := get_eval hv ex i ei.left
    obtain ⟨b,eb,hb⟩ := add_packed ha hz ew ea Within.arg.fst
    have e := paid_eval eb (work_eval room ew Within.arg.snd.fst)
    have recCall := Within.self.app (Within.arg (x:=.pair (num i.val) t)).right ev
    refine ⟨b,?_,hb⟩
    rw [row_next,List.length_cons,Nat.succ_mul (xs.length+1) (rowCost n w B)]
    apply (Within.arg.yes (Within.lam.app recCall e)).mono
    unfold rowCost
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.row_counted
