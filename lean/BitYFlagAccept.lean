module

public import BitYPrivateExtractAdapter
public import BitYPreLogic
public import BitPrivatePointInput

@[expose] public section

/-! Check the factor labels and accumulate the factored product in one
visit per list cell. The recursive answer is bound once and reused. -/
noncomputable section
namespace BitYFlagAccept
open BitXCode BitYCost BitYPre BitYPrivate
open BitYArithmetic (primeCode primePrice prime_counted powCost)
open BitPrivatePointInput (acceptTest labels)
open SmallPart (Factors value)
open BitXCode (index)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000


noncomputable def andCode (p q : T) := T.app (.app YPrograms.code.Bool.and p) q

noncomputable def combine : T :=
  let old := T.fst .outer
  let p := T.fst (.fst old)
  let e := T.snd (.fst old)
  let y := T.snd (.snd .outer)
  let prime := T.app primeCode p
  let label := T.app (.app leCode p) y
  let pos := T.app (.app ltCode (.literal (num 0))) e
  let good := andCode (andCode prime (andCode label pos)) (.fst .arg)
  let pow := T.app (.app powCode p) e
  .mk good (.app (.app mulCode pow) (.snd .arg))

noncomputable def loop : T :=
  .branch .arg (.literal (.pair (.bit true) (num 1)))
    (.app (.lam combine) (.app .self (.snd .arg)))

noncomputable def answer (y : ℕ) (fs : Factors) := T.pair (.bit (labels y fs)) (num (value fs))

noncomputable def work : Factors → ℕ
  | [] => 10
  | (p,e)::tail => work tail + primePrice p.size + 38*p.size + powCost p e +
    (p^e).size*(64*(value tail).size+60)+400

noncomputable def frame (y : ℕ) (fs : Factors) := T.pair (factorsTree fs) (.pair loop (num y))

theorem run (y : ℕ) (fs : Factors) :
    Within loop (frame y fs) (answer y fs) (work fs) := by
  induction fs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by change 4≤10; decide)
  | cons pe tail ih =>
    obtain ⟨p,e⟩ := pe
    let env := T.pair (answer y tail) (.pair combine (frame y ((p,e)::tail)))
    have pr : Within (.fst (.fst (.fst .outer))) env (num p) 6 := Within.outer.left.left.left
    have er : Within (.snd (.fst (.fst .outer))) env (num e) 6 := Within.outer.left.left.right
    have yr : Within (.snd (.snd .outer)) env (num y) 5 := Within.outer.right.right
    have label : Within (.fst .arg) env (.bit (labels y tail)) 3 := Within.arg.left
    have prod : Within (.snd .arg) env (num (value tail)) 3 := Within.arg.right
    have check : Within (.app primeCode (.fst (.fst (.fst .outer)))) env
        (.bit (NativeLiteralPrimeTest.test p)) (6+primePrice p.size) := by
      obtain ⟨_,le,h⟩ := pr
      exact Within.mono (prime_counted h) (by omega)
    have ok := and_apply (and_apply check (and_apply (le_apply pr yr)
      (lt_apply (Within.literal (y:=num 0)) er))) label
    have lab : labels y ((p,e)::tail) =
        ((NativeLiteralPrimeTest.test p && (decide (p≤y) && decide (0<e))) && labels y tail) := by
      by_cases a : p≤y <;> by_cases b : 0<e <;> simp [labels,a,b]
    have body := ok.mk (mul_apply (pow_apply pr er) prod)
    have arg : Within .arg (frame y ((p,e)::tail)) (factorsTree ((p,e)::tail)) 2 := Within.arg
    rw [answer,lab,SmallPart.value,work]
    refine (Within.yes arg (Within.app Within.lam (Within.app Within.self arg.right ih) body)).mono ?_
    have m := min_le_left p.size y.size
    have z : min (0:ℕ).size e.size≤0 := min_le_left _ _
    omega

noncomputable def verify : T := andCode (.app (.app ltCode (.literal (num 0))) (.fst .outer))
  (andCode (.fst .arg) (.app (.app eqCode (.snd .arg)) (.fst .outer)))

noncomputable def body : T :=
  .app (.mk (.literal verify) (.mk (index 1) (.literal .nil)))
    (.app (.mk (.literal loop) (index 2)) (index 0))

noncomputable def code : T := .lam (.lam (.lam body))

noncomputable def price (fs : Factors) := work fs+76*(value fs).size+360

theorem body_run (y n : ℕ) (fs : Factors) (ρ : T) :
    let env := T.pair (factorsTree fs) (.pair body (.pair (num n)
      (.pair (.lam body) (.pair (num y) (.pair (.lam (.lam body)) ρ)))))
    Within body env (.bit (acceptTest y n fs)) (price fs) := by
  intro env
  let next := T.pair (answer y fs) (.pair verify (.pair (num n) .nil))
  have f := indexed 0 (ρ:=env) (x:=factorsTree fs) rfl
  have a := indexed 1 (ρ:=env) (x:=num n) rfl
  have b := indexed 2 (ρ:=env) (x:=num y) rfl
  have nr : Within (.fst .outer) next (num n) 4 := Within.outer.left
  have label : Within (.fst .arg) next (.bit (labels y fs)) 3 := Within.arg.left
  have prod : Within (.snd .arg) next (num (value fs)) 3 := Within.arg.right
  have post := and_apply (lt_apply (Within.literal (y:=num 0)) nr)
    (and_apply label (eq_apply prod nr))
  have c := Within.app (Within.mk (Within.literal (y:=loop)) b) f (run y fs)
  unfold acceptTest
  rw [BitPrivatePointInput.value_eq]
  refine (Within.app (Within.mk Within.literal (Within.mk a Within.literal)) c post).mono ?_
  have m := min_le_left (value fs).size n.size
  have z : min (0:ℕ).size n.size≤0 := min_le_left _ _
  unfold price
  omega

theorem repr {fs : Factors} {t : T} (h : RFactors fs t) : t=factorsTree fs := by
  induction fs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,r⟩ := h
    rw [ih r]
    rfl

abbrev Rule := Arrow RN fun _ => Arrow RN fun _ => Arrow RFactors fun _ => RB

theorem rule (ρ : T) : Realizes Rule acceptTest code ρ := by
  apply Realizes.lam
  rintro y _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro fs t h
  rw [repr h]
  exact ⟨_,(body_run y n fs ρ).value,rfl⟩

theorem counted {A B C ρ t : T} {i j k y n : ℕ} {fs : Factors}
    (a : Within A ρ (num y) i) (b : Within B ρ (num n) j) (c : Within C ρ t k)
    (r : RFactors fs t) :
    Within (.app (.app (.app code A) B) C) ρ (.bit (acceptTest y n fs)) (i+j+k+price fs+6) := by
  rw [repr r] at c
  exact (Within.app (.app (.app .lam a .lam) b .lam) c (body_run y n fs ρ)).mono (by omega)

end BitYFlagAccept
set_option linter.hashCommand false in
#print axioms BitYFlagAccept.rule
