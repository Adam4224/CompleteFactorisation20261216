module

public import BitXCodeNatAdd
public import BitXData

@[expose] public section

/-! Least-significant-first comparison. A single bit records whether the
already scanned low part wins in case the remaining high parts tie. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 6000

def tieStep (x y tie : T) : T :=
  .branch x (.branch y tie (.literal (.bit true))) (.branch y (.literal (.bit false)) tie)

private def tie (m n : ℕ) (c : Bool) : Bool :=
  if m%2=1 then (if n%2=1 then c else false)
  else (if n%2=1 then true else c)

private theorem tie_eval {ρ x y t : T} {m n : ℕ} {c : Bool}
    (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) (flag : Eval t ρ (.bit c)) :
    Eval (tieStep (.fst x) (.fst y) t) ρ (.bit (tie m n c)) := by
  unfold tie
  by_cases u : m%2=1
  · rw [ite_eq_left u]
    refine .yes (a.odd u) ?_
    by_cases v : n%2=1
    · rw [ite_eq_left v]
      exact .yes (b.odd v) flag
    · rw [ite_eq_right v]
      exact .no (b.even v) .literal
  · rw [ite_eq_right u]
    refine .no (a.even u) ?_
    by_cases v : n%2=1
    · rw [ite_eq_left v]
      exact .yes (b.odd v) .literal
    · rw [ite_eq_right v]
      exact .no (b.even v) flag

private theorem tie_spec (m n : ℕ) (c : Bool) :
    decide (m<n+c.toNat) = decide (m/2<n/2+(tie m n c).toNat) := by
  apply decide_eq_decide.mpr
  unfold tie
  split <;> split <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

def compareBody : T :=
  let x := T.fst .arg
  let y := T.fst (.snd .arg)
  let c := T.snd (.snd .arg)
  .branch x
    (.branch y c (.literal (.bit true)))
    (.branch y (.literal (.bit false)) (.app .self
      (.mk (.snd x) (.mk (.snd y) (tieStep (.fst x) (.fst y) c)))))

theorem compare_body (ρ : T) (m n : ℕ) (c : Bool) :
    Eval compareBody (.pair (.pair (num m) (.pair (num n) (.bit c))) (.pair compareBody ρ))
      (.bit (decide (m<n+c.toNat))) := by
  induction m using Nat.strong_induction_on generalizing n c with
  | ind m ih =>
    by_cases hm : m=0
    · subst m
      refine .no (Eval.zero (Eval.left .arg)) ?_
      by_cases hn : n=0
      · subst n
        rw [show decide (0<0+c.toNat)=c by cases c <;> decide]
        exact .no (Eval.zero (Eval.left (Eval.right .arg))) (Eval.right (Eval.right .arg))
      · rw [decide_eq_true (show 0<n+c.toNat by omega)]
        exact Eval.positive (Eval.left (Eval.right .arg)) (by omega) .literal
    refine Eval.positive (Eval.left .arg) (by omega) ?_
    by_cases hn : n=0
    · subst n
      rw [decide_eq_false (show ¬m<0+c.toNat by cases c <;> simp; omega)]
      exact .no (Eval.zero (Eval.left (Eval.right .arg))) .literal
    rw [tie_spec]
    exact Eval.positive (Eval.left (Eval.right .arg)) (by omega)
      (.app .self (.mk (Eval.half (Eval.left .arg))
        (.mk (Eval.half (Eval.left (Eval.right .arg)))
          (tie_eval (Eval.left .arg) (Eval.left (Eval.right .arg)) (Eval.right (Eval.right .arg)))))
        (ih (m/2) (by omega) (n/2) (tie m n c)))

def compareEntry (c : Bool) : T :=
  .app (.lam compareBody) (.mk (.fst .arg) (.mk (.snd .arg) (.literal (.bit c))))

def ltCode := binary (compareEntry false)
def leCode := binary (compareEntry true)

theorem lt_body (ρ : T) (m n : ℕ) :
    Eval (compareEntry false) (Frame (compareEntry false) ρ m n) (.bit (decide (m<n))) :=
  .app .lam (.mk .first (.mk .second .literal)) (compare_body _ m n false)

theorem le_body (ρ : T) (m n : ℕ) :
    Eval (compareEntry true) (Frame (compareEntry true) ρ m n) (.bit (decide (m≤n))) := by
  rw [show decide (m≤n) = decide (m<n+true.toNat) by
    apply decide_eq_decide.mpr; simp]
  exact .app .lam (.mk .first (.mk .second .literal)) (compare_body _ m n true)

theorem lt_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app ltCode x) y) ρ (.bit (decide (m<n))) :=
  binary_eval (fun cap => lt_body cap m n) a b

theorem le_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app leCode x) y) ρ (.bit (decide (m≤n))) :=
  binary_eval (fun cap => le_body cap m n) a b

def eqBody : T :=
  .branch (.app (.app ltCode (.fst .arg)) (.snd .arg))
    (.app (.app leCode (.fst .arg)) (.snd .arg)) (.literal (.bit false))

def eqCode := binary eqBody

theorem eq_body (ρ : T) (m n : ℕ) :
    Eval eqBody (Frame eqBody ρ m n) (.bit (decide (m=n))) := by
  have lt := lt_eval (Eval.first (body:=eqBody) (ρ:=ρ) (m:=m) (n:=n)) .second
  by_cases h : m<n
  · rw [decide_eq_true h] at lt
    rw [decide_eq_false h.ne]
    exact .yes lt .literal
  · rw [decide_eq_false h] at lt
    rw [show decide (m=n)=decide (m≤n) by apply decide_eq_decide.mpr; omega]
    exact .no lt (le_eval .first .second)

theorem eq_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app eqCode x) y) ρ (.bit (decide (m=n))) :=
  binary_eval (fun cap => eq_body cap m n) a b

theorem binary_dec {body : T} (p : ℕ→ℕ→Prop) (d : ∀ m n,Decidable (p m n))
    (proof : ∀ ρ m n, Eval body (Frame body ρ m n) (.bit (@decide (p m n) (d m n)))) (ρ : T) :
    Realizes (Arrow RN (fun m => Arrow RN (fun n => RD (p m n)))) d (binary body) ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  exact ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (proof _ m n),rfl⟩

theorem nat_decLt (ρ : T) :
    Realizes (Arrow RN (fun m => Arrow RN (fun n => RD (m<n)))) Nat.decLt ltCode ρ :=
  binary_dec (· < ·) Nat.decLt lt_body ρ

theorem nat_decLe (ρ : T) :
    Realizes (Arrow RN (fun m => Arrow RN (fun n => RD (m≤n)))) Nat.decLe leCode ρ :=
  binary_dec (· ≤ ·) Nat.decLe le_body ρ

theorem nat_decEq (ρ : T) :
    Realizes (Arrow RN (fun m => Arrow RN (fun n => RD (m=n)))) Nat.decEq eqCode ρ :=
  binary_dec (· = ·) Nat.decEq eq_body ρ

theorem nat_beq (ρ : T) : Realizes (Arrow RN (fun _ => Arrow RN (fun _ => RB))) Nat.beq eqCode ρ := by
  apply Realizes.lam
  rintro m x rfl
  apply Realizes.lam
  rintro n y rfl
  refine ⟨_,.app .lam (.mk (Eval.left .outer) .arg) (eq_body _ m n),?_⟩
  change T.bit (decide (m=n))=T.bit (m==n)
  by_cases h : m=n
  · simp [h]
  · rw [beq_eq_false_iff_ne.mpr h,decide_eq_false h]

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_decEq
set_option linter.hashCommand false in
#print axioms BitXCode.nat_beq
