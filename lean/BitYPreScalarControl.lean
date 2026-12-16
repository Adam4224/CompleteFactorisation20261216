module

public import BitYCost
public import BitYArithmetic
public import GuardedCantorArithmetic

@[expose] public section

/-! A direct binary recursion for the guarded scalar loop. A failed
recursive call or double is returned without an add or a later stage. -/
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic

abbrev scalarFrameControl (x b ρ : T) : T := .pair x (.pair b ρ)

def resultTree {A : Type*} (encode : A → T) : Result A → T
  | .ok a => .pair (.tag 0) (.pair (encode a) .nil)
  | .factor d => .pair (.tag 1) (.pair (num d) .nil)
  | .invalid => .pair (.tag 2) .nil

def scalarDoubleBack : T :=
  let saved := T.snd (.snd .outer)
  let cap := T.snd (.snd saved)
  let add := T.fst cap
  let base := T.fst (.snd cap)
  let odd := T.fst (.fst saved)
  .branch (.fst .arg) (.branch odd .arg (.app (.app add (.fst (.snd .arg))) base)) .arg

def scalarRecBack : T :=
  let add := T.fst (.snd (.snd .outer))
  let current := T.fst (.snd .arg)
  .branch (.fst .arg) (.app (.lam scalarDoubleBack) (.app (.app add current) current)) .arg

def scalarLoop : T :=
  .branch .arg (.snd (.snd .outer)) (.app (.lam scalarRecBack) (.app .self (.snd .arg)))

def scalarCap (add base zero : T) : T := .pair add (.pair base zero)

def scalarResult {A : Type*} (add : A → A → Result A) (unit base : A) (k : ℕ) : Result A :=
  if k=0 then .ok unit else
    (scalarResult add unit base k.div2).bind fun b => (add b b).bind fun d =>
      if k.bodd then add d base else .ok d
termination_by k
decreasing_by exact Nat.binaryRec_decreasing ‹k≠0›

def BoundedAdd {A : Type*} (encode : A → T) (add : A → A → Result A) (fn : T)
    (well : A → Prop) (cost : ℕ) : Prop :=
  ∀ x y, well x → well y → ∃ intermediate i j,
    Call fn (encode x) intermediate i ∧ Call intermediate (encode y) (resultTree encode (add x y)) j ∧ i+j ≤ cost

def AdditionClosed {A : Type*} (add : A → A → Result A) (well : A → Prop) : Prop :=
  ∀ x y z, well x → well y → add x y = .ok z → well z

def TotalAdd {A : Type*} (enc : A → T) (op : A → A → Result A) (add : T) : Prop :=
  ∀ x y, ∃ f, Apply add (enc x) f ∧ Apply f (enc y) (resultTree enc (op x y))

theorem scalarResult_closed {A : Type*} {add : A → A → Result A} {unit base out : A} {well : A → Prop}
    (proper : AdditionClosed add well) (u : well unit) (b : well base)
    (k : ℕ) (result : scalarResult add unit base k = .ok out) : well out := by
  induction k using Nat.strong_induction_on generalizing out with
  | ind k ih =>
    rw [scalarResult] at result
    by_cases nil : k = 0
    · rw [ite_eq_left nil] at result
      rwa [← Result.ok.inj result]
    · rw [ite_eq_right nil] at result
      cases a : scalarResult add unit base k.div2 with
      | factor d => rw [a] at result; cases result
      | invalid => rw [a] at result; cases result
      | ok x =>
        have h := ih k.div2 (Nat.binaryRec_decreasing nil) a
        rw [a,Result.bind] at result
        cases dbl : add x x with
        | factor d => rw [dbl] at result; cases result
        | invalid => rw [dbl] at result; cases result
        | ok y =>
          have next := proper x x y h h dbl
          rw [dbl,Result.bind] at result
          split at result
          · exact proper y base out next b result
          · rwa [← Result.ok.inj result]

theorem bodd_value (k : ℕ) : decide (k%2=1) = k.bodd := by
  have s := Nat.bodd_add_div2 k
  cases h : k.bodd with
  | false =>
    simp only [h,Bool.toNat_false] at s
    exact decide_eq_false (show k%2≠1 by omega)
  | true =>
    simp only [h,Bool.toNat_true] at s
    exact decide_eq_true (show k%2=1 by omega)

private theorem finish_double {A : Type*} {enc : A → T} {op : A → A → Result A} {add : T}
    {valid : A → Prop} {cost k : ℕ} {unit base x : A} (b : valid base)
    (calls : BoundedAdd enc op add valid cost) (r : Result A) (hr : ∀ d, r=.ok d → valid d) :
    Within scalarDoubleBack (scalarFrameControl (resultTree enc r) scalarDoubleBack
      (scalarFrameControl (resultTree enc (.ok x)) scalarRecBack (scalarFrameControl (num k) scalarLoop
        (scalarCap add (enc base) (resultTree enc (.ok unit))))))
      (resultTree enc (r.bind fun d => if k.bodd then op d base else .ok d)) (cost+40) := by
  cases r with
  | factor d => exact (Within.yes Within.arg.left Within.arg).mono (by omega)
  | invalid => exact (Within.yes Within.arg.left Within.arg).mono (by omega)
  | ok d =>
    let env := scalarFrameControl (resultTree enc (.ok d)) scalarDoubleBack
      (scalarFrameControl (resultTree enc (.ok x)) scalarRecBack (scalarFrameControl (num k) scalarLoop
        (scalarCap add (enc base) (resultTree enc (.ok unit)))))
    let saved := T.snd (.snd .outer)
    let cap := T.snd (.snd saved)
    have number : BitXHeap.Tree.Counted (.fst saved) env (num k) 6 :=
      .fst (.snd (.snd (.snd (.snd .env))))
    have odd : Within (.fst (.fst saved)) env (.bit k.bodd) 7 := by
      rw [← bodd_value]
      exact exact_cost (BitYArithmetic.low number)
    have tag : Within (.fst .arg) env .nil 3 := Within.arg.left
    cases bit : k.bodd with
    | false =>
      rw [bit] at odd
      exact (Within.no tag (Within.no (b := .app (.app (.fst cap) (.fst (.snd .arg))) (.fst (.snd cap)))
        odd Within.arg)).mono (by omega)
    | true =>
      rw [bit] at odd
      obtain ⟨f,i,j,left,right,le⟩ := calls d base (hr d rfl) b
      have fn : Within (.fst cap) env add 8 := Within.outer.right.right.right.right.left
      have arg : Within (.fst (.snd .arg)) env (enc d) 4 := Within.arg.right.left
      have second : Within (.fst (.snd cap)) env (enc base) 9 := Within.outer.right.right.right.right.right.left
      exact (Within.no tag (Within.yes (a := .arg) odd (right.run (left.run fn arg) second))).mono (by omega)

private theorem finish_recursive {A : Type*} {enc : A → T} {op : A → A → Result A} {add : T}
    {valid : A → Prop} {cost k : ℕ} {unit base : A} (b : valid base) (closed : AdditionClosed op valid)
    (calls : BoundedAdd enc op add valid cost) (r : Result A) (hr : ∀ d, r=.ok d → valid d) :
    Within scalarRecBack (scalarFrameControl (resultTree enc r) scalarRecBack
      (scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit)))))
      (resultTree enc (r.bind fun x => (op x x).bind fun d => if k.bodd then op d base else .ok d))
      (2*cost+66) := by
  cases r with
  | factor d => exact (Within.yes Within.arg.left Within.arg).mono (by omega)
  | invalid => exact (Within.yes Within.arg.left Within.arg).mono (by omega)
  | ok x =>
    let env := scalarFrameControl (resultTree enc (.ok x)) scalarRecBack
      (scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit))))
    obtain ⟨f,i,j,left,right,le⟩ := calls x x (hr x rfl) (hr x rfl)
    have fn : Within (.fst (.snd (.snd .outer))) env add 6 := Within.outer.right.right.left
    have arg : Within (.fst (.snd .arg)) env (enc x) 4 := Within.arg.right.left
    have tag : Within (.fst .arg) env .nil 3 := Within.arg.left
    have done := finish_double (unit := unit) (x := x) (k := k) b calls (op x x)
      (fun d hit => closed x x d (hr x rfl) (hr x rfl) hit)
    exact (Within.no (b := .arg) tag (Within.app Within.lam (right.run (left.run fn arg) arg) done)).mono (by omega)

def scalarLoopCost (k cost : ℕ) : ℕ := k.size*(2*cost+85)+8

theorem scalar_loop {A : Type*} {enc : A → T} {op : A → A → Result A} {add : T}
    {valid : A → Prop} {cost : ℕ} {unit base : A} (u : valid unit) (b : valid base)
    (closed : AdditionClosed op valid) (calls : BoundedAdd enc op add valid cost) (k : ℕ) :
    Within scalarLoop (scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit))))
      (resultTree enc (scalarResult op unit base k)) (scalarLoopCost k cost) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scalarResult]
    by_cases zero : k = 0
    · subst k
      rw [ite_eq_left rfl, num_zero]
      refine (Within.no (b := .app (.lam scalarRecBack) (.app .self (.snd .arg))) Within.arg
        Within.outer.right.right).mono (by simp [scalarLoopCost])
    · let env := scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit)))
      have positive : 0<k := Nat.pos_of_ne_zero zero
      have digit : BitXHeap.Tree.Counted .arg env (num k) 2 := .fst .env
      have recResult := ih k.div2 (Nat.binaryRec_decreasing zero)
      have next := finish_recursive (unit := unit) (k := k) b closed calls (scalarResult op unit base k.div2)
        (fun d hit => scalarResult_closed closed u b k.div2 hit)
      rw [ite_eq_right zero]
      have path := Within.positive (a := .snd (.snd .outer)) (exact_cost digit) positive
        (Within.app Within.lam (Within.app Within.self (exact_cost (BitYArithmetic.half digit)) recResult) next)
      exact path.mono (by
        unfold scalarLoopCost
        rw [Nat.div2_val,BitYArithmetic.half_size positive,Nat.add_mul,one_mul]
        omega)

private theorem finish_double_value {A : Type*} {enc : A → T} {op : A → A → Result A} {add : T}
    (calls : TotalAdd enc op add) (unit base x : A) (k : ℕ) (r : Result A) :
    Eval scalarDoubleBack (scalarFrameControl (resultTree enc r) scalarDoubleBack
      (scalarFrameControl (resultTree enc (.ok x)) scalarRecBack (scalarFrameControl (num k) scalarLoop
        (scalarCap add (enc base) (resultTree enc (.ok unit))))))
      (resultTree enc (r.bind fun d => if k.bodd then op d base else .ok d)) := by
  cases r with
  | factor d => exact .yes (Eval.left .arg) .arg
  | invalid => exact .yes (Eval.left .arg) .arg
  | ok d =>
    let env := scalarFrameControl (resultTree enc (.ok d)) scalarDoubleBack
      (scalarFrameControl (resultTree enc (.ok x)) scalarRecBack (scalarFrameControl (num k) scalarLoop
        (scalarCap add (enc base) (resultTree enc (.ok unit)))))
    let saved := T.snd (.snd .outer)
    let cap := T.snd (.snd saved)
    have number : BitXHeap.Tree.Counted (.fst saved) env (num k) 6 :=
      .fst (.snd (.snd (.snd (.snd .env))))
    have odd : Eval (.fst (.fst saved)) env (.bit k.bodd) := by
      rw [← bodd_value]
      exact (BitYArithmetic.low number).value
    have tag : Eval (.fst .arg) env .nil := Eval.left .arg
    cases bit : k.bodd with
    | false => rw [bit] at odd; exact .no tag (.no odd .arg)
    | true =>
      rw [bit] at odd
      obtain ⟨f,left,right⟩ := calls d base
      have fn : Eval (.fst cap) env add := Eval.left (Eval.right (Eval.right (Eval.right (Eval.right .outer))))
      have arg : Eval (.fst (.snd .arg)) env (enc d) := Eval.left (Eval.right .arg)
      have second : Eval (.fst (.snd cap)) env (enc base) :=
        Eval.left (Eval.right (Eval.right (Eval.right (Eval.right (Eval.right .outer)))))
      exact .no tag (.yes odd (right.run (left.run fn arg) second))

private theorem finish_recursive_value {A : Type*} {enc : A → T} {op : A → A → Result A} {add : T}
    (calls : TotalAdd enc op add) (unit base : A) (k : ℕ) (r : Result A) :
    Eval scalarRecBack (scalarFrameControl (resultTree enc r) scalarRecBack
      (scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit)))))
      (resultTree enc (r.bind fun x => (op x x).bind fun d => if k.bodd then op d base else .ok d)) := by
  cases r with
  | factor d => exact .yes (Eval.left .arg) .arg
  | invalid => exact .yes (Eval.left .arg) .arg
  | ok x =>
    let env := scalarFrameControl (resultTree enc (.ok x)) scalarRecBack
      (scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit))))
    obtain ⟨f,left,right⟩ := calls x x
    have fn : Eval (.fst (.snd (.snd .outer))) env add := Eval.left (Eval.right (Eval.right .outer))
    have arg : Eval (.fst (.snd .arg)) env (enc x) := Eval.left (Eval.right .arg)
    have tag : Eval (.fst .arg) env .nil := Eval.left .arg
    exact .no tag (.app .lam (right.run (left.run fn arg) arg) (finish_double_value calls unit base x k (op x x)))

theorem scalar_loop_value {A : Type*} {enc : A → T} {op : A → A → Result A} {add : T}
    (calls : TotalAdd enc op add) (unit base : A) (k : ℕ) :
    Eval scalarLoop (scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit))))
      (resultTree enc (scalarResult op unit base k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scalarResult]
    by_cases zero : k = 0
    · subst k
      rw [ite_eq_left rfl,num_zero]
      exact .no .arg (Eval.right (Eval.right .outer))
    · rw [ite_eq_right zero]
      let env := scalarFrameControl (num k) scalarLoop (scalarCap add (enc base) (resultTree enc (.ok unit)))
      have digit : BitXHeap.Tree.Counted .arg env (num k) 2 := .fst .env
      have recResult := ih k.div2 (Nat.binaryRec_decreasing zero)
      exact Eval.positive digit.value (Nat.pos_of_ne_zero zero) (.app .lam
        (.app .self (BitYArithmetic.half digit).value recResult)
        (finish_recursive_value calls unit base k (scalarResult op unit base k.div2)))

end BitYPre
