module

public import BitXCodeNatSub

@[expose] public section

/-! Binary long division. Each recursive return carries both quotient and
remainder, so a new dividend digit requires only a shift, comparison and
at most one subtraction. Zero divisors follow Nat.div and Nat.mod. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 10000

private theorem qr {m d q r : ℕ} (split : m=r+d*q) (small : r<d) :
    m/d=q ∧ m%d=r := by
  rw [split,Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.zero_add]
  exact ⟨rfl,rfl⟩

def divStep : T :=
  let x := T.fst (.fst .outer)
  let d := T.snd (.fst .outer)
  let q := T.fst .arg
  let r := withDigit (.snd .arg) (.fst x)
  .branch (.app (.app ltCode r) d)
    (.mk (.mk (.literal (.bit true)) q) (.app (.app subCode r) d))
    (.mk (.app doubleCode q) r)

def divLoop : T :=
  .branch (.fst .arg) (.literal (.pair .nil .nil))
    (.app (.lam divStep) (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))))

theorem div_loop (ρ : T) (m d : ℕ) (pos : 0<d) :
    Eval divLoop (Frame divLoop ρ m d) (.pair (num (m/d)) (num (m%d))) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hz : m=0
    · subst m
      rw [Nat.zero_div,Nat.zero_mod,num_zero]
      exact .no (Eval.zero .first) .literal
    refine Eval.positive .first (by omega) ?_
    refine .app .lam (.app .self (.mk (Eval.half .first) .second) (ih (m/2) (by omega))) ?_
    let q := m/2/d
    let r := m/2%d
    let s := 2*r+m%2
    let frame := T.pair (.pair (num q) (num r)) (.pair divStep (Frame divLoop ρ m d))
    have x : Eval (.fst (.fst .outer)) frame (num m) := Eval.left (Eval.left .outer)
    have denom : Eval (.snd (.fst .outer)) frame (num d) := Eval.right (Eval.left .outer)
    have quotient : Eval (.fst .arg) frame (num q) := Eval.left .arg
    have rest : Eval (.snd .arg) frame (num r) := Eval.right .arg
    have next := withLow_eval rest x
    have test := lt_eval next denom
    have split : m=s+d*(2*q) := by
      rw [Nat.mul_left_comm d 2 q]
      have parts : r+d*q=m/2 := Nat.mod_add_div _ _
      unfold s
      omega
    by_cases less : s<d
    · obtain ⟨eq,er⟩ := qr split less
      rw [eq,er]
      rw [decide_eq_true less] at test
      exact .yes test (.mk (double_eval quotient) next)
    · have small : r<d := Nat.mod_lt _ pos
      have spec : m=(s-d)+d*(2*q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      obtain ⟨eq,er⟩ := qr spec (by unfold s; omega)
      rw [eq,er,num_odd]
      rw [decide_eq_false less] at test
      exact .no test (.mk (.mk .literal quotient) (sub_eval next denom))

def divModBody : T :=
  .branch (.snd .arg) (.mk (.literal .nil) (.fst .arg)) (.app (.lam divLoop) .arg)

def divModCode := binary divModBody

theorem divMod_body (ρ : T) (m d : ℕ) :
    Eval divModBody (Frame divModBody ρ m d) (.pair (num (m/d)) (num (m%d))) := by
  by_cases h : d=0
  · subst d
    rw [Nat.div_zero,Nat.mod_zero,num_zero]
    exact .no (Eval.zero .second) (.mk .literal .first)
  · exact Eval.positive .second (by omega) (.app .lam .arg (div_loop _ m d (by omega)))

theorem divMod_eval {x y ρ : T} {m d : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num d)) :
    Eval (.app (.app divModCode x) y) ρ (.pair (num (m/d)) (num (m%d))) :=
  binary_eval (fun cap => divMod_body cap m d) a b

def divBody := T.fst (.app (.lam divModBody) .arg)
def modBody := T.snd (.app (.lam divModBody) .arg)
def divCode := binary divBody
def modCode := binary modBody

theorem div_body (ρ : T) (m d : ℕ) : Eval divBody (Frame divBody ρ m d) (num (m/d)) :=
  Eval.left (.app .lam .arg (divMod_body _ m d))

theorem mod_body (ρ : T) (m d : ℕ) : Eval modBody (Frame modBody ρ m d) (num (m%d)) :=
  Eval.right (.app .lam .arg (divMod_body _ m d))

theorem div_eval {x y ρ : T} {m d : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num d)) :
    Eval (.app (.app divCode x) y) ρ (num (m/d)) :=
  binary_eval (fun cap => div_body cap m d) a b

theorem mod_eval {x y ρ : T} {m d : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num d)) :
    Eval (.app (.app modCode x) y) ρ (num (m%d)) :=
  binary_eval (fun cap => mod_body cap m d) a b

theorem nat_div (ρ : T) : Realizes RN₂ Nat.div divCode ρ := binary_nat div_body ρ
theorem nat_mod (ρ : T) : Realizes RN₂ Nat.mod modCode ρ := binary_nat mod_body ρ

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_div
set_option linter.hashCommand false in
#print axioms BitXCode.nat_mod
