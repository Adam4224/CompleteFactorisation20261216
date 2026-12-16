module

public import BitYPreScalarControl
public import BitXStruct
public import BitXSelect

@[expose] public section

/-! Relate the compact scalar loop to the compiler's representation,
which leaves unused record tails unconstrained. -/
namespace BitYPre

open BitXCode GuardedCantorArithmetic

def RResult {A : Type*} (R : Rel A) : Rel (Result A) :=
  Result.rec (motive := fun _ => T → Prop)
    (fun a => more (variantTag 0) (more (R a) fun _ => True))
    (fun d => more (variantTag 1) (more (RN d) fun _ => True))
    (more (variantTag 2) fun _ => True)

def RelatedAdd {A : Type*} (R : Rel A) (op : A → A → Result A) (add : T) : Prop :=
  Arrow R (fun _ => Arrow R (fun _ => RResult R)) op add

abbrev fp (x b ρ : T) : T := .pair x (.pair b ρ)

private theorem double_rel {A : Type*} {R : Rel A} {op : A → A → Result A} {add baseTree unitTree : T}
    {base : A} (ba : R base baseTree) (calls : RelatedAdd R op add) (k : ℕ) {r : Result A}
    {v prior : T} (hr : RResult R r v) :
    ∃ y, Eval scalarDoubleBack (fp v scalarDoubleBack
      (fp prior scalarRecBack (fp (num k) scalarLoop (scalarCap add baseTree unitTree)))) y ∧
      RResult R (r.bind fun d => if k.bodd then op d base else .ok d) y := by
  let env := fp v scalarDoubleBack (fp prior scalarRecBack (fp (num k) scalarLoop (scalarCap add baseTree unitTree)))
  have tag : Eval (.fst .arg) env v.left := .fst .arg
  cases r with
  | factor d =>
    have eq : v.left = .tag 1 := hr.1
    rw [eq] at tag
    exact ⟨v,.yes tag .arg,hr⟩
  | invalid =>
    have eq : v.left = .tag 2 := hr.1
    rw [eq] at tag
    exact ⟨v,.yes tag .arg,hr⟩
  | ok d =>
    have eq : v.left = .nil := hr.1
    rw [eq] at tag
    let saved := T.snd (.snd .outer)
    let cap := T.snd (.snd saved)
    have current : BitXHeap.Tree.Counted (.fst saved) env (num k) 6 := .fst (.snd (.snd (.snd (.snd .env))))
    have odd : Eval (.fst (.fst saved)) env (.bit k.bodd) := by
      rw [← bodd_value]
      exact (BitYArithmetic.low current).value
    cases seen : k.bodd with
    | false => rw [seen] at odd; exact ⟨v,.no tag (.no odd .arg),hr⟩
    | true =>
      rw [seen] at odd
      obtain ⟨f,left,related⟩ := calls d v.right.left hr.2.1
      obtain ⟨y,right,ok⟩ := related base baseTree ba
      have fn : Eval (.fst cap) env add := Eval.left (Eval.right (Eval.right (Eval.right (Eval.right .outer))))
      have arg : Eval (.fst (.snd .arg)) env v.right.left := .fst (.snd .arg)
      have second : Eval (.fst (.snd cap)) env baseTree :=
        Eval.left (Eval.right (Eval.right (Eval.right (Eval.right (Eval.right .outer)))))
      exact ⟨y,.no tag (.yes odd (right.run (left.run fn arg) second)),ok⟩

private theorem rec_rel {A : Type*} {R : Rel A} {op : A → A → Result A} {add baseTree unitTree : T}
    {base : A} (ba : R base baseTree) (calls : RelatedAdd R op add) (k : ℕ) {r : Result A}
    {v : T} (hr : RResult R r v) :
    ∃ y, Eval scalarRecBack (fp v scalarRecBack (fp (num k) scalarLoop (scalarCap add baseTree unitTree))) y ∧
      RResult R (r.bind fun x => (op x x).bind fun d => if k.bodd then op d base else .ok d) y := by
  let env := fp v scalarRecBack (fp (num k) scalarLoop (scalarCap add baseTree unitTree))
  have tag : Eval (.fst .arg) env v.left := .fst .arg
  cases r with
  | factor d =>
    have eq : v.left = .tag 1 := hr.1
    rw [eq] at tag
    exact ⟨v,.yes tag .arg,hr⟩
  | invalid =>
    have eq : v.left = .tag 2 := hr.1
    rw [eq] at tag
    exact ⟨v,.yes tag .arg,hr⟩
  | ok d =>
    have eq : v.left = .nil := hr.1
    rw [eq] at tag
    obtain ⟨f,left,related⟩ := calls d v.right.left hr.2.1
    obtain ⟨u,right,ok⟩ := related d v.right.left hr.2.1
    have fn : Eval (.fst (.snd (.snd .outer))) env add := Eval.left (Eval.right (Eval.right .outer))
    have arg : Eval (.fst (.snd .arg)) env v.right.left := .fst (.snd .arg)
    obtain ⟨y,e,rest⟩ := double_rel (unitTree := unitTree) (prior := v) ba calls k ok
    exact ⟨y,.no tag (.app .lam (right.run (left.run fn arg) arg) e),rest⟩

theorem scalar_rel {A : Type*} {R : Rel A} {op : A → A → Result A} {add baseTree unitTree : T}
    {unit base : A} (ua : RResult R (.ok unit) unitTree) (ba : R base baseTree)
    (calls : RelatedAdd R op add) (k : ℕ) :
    ∃ y, Eval scalarLoop (fp (num k) scalarLoop (scalarCap add baseTree unitTree)) y ∧
      RResult R (scalarResult op unit base k) y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scalarResult]
    by_cases zero : k=0
    · subst k
      rw [ite_eq_left rfl,num_zero]
      exact ⟨unitTree,.no .arg (Eval.right (Eval.right .outer)),ua⟩
    · rw [ite_eq_right zero]
      let env := fp (num k) scalarLoop (scalarCap add baseTree unitTree)
      have digit : BitXHeap.Tree.Counted .arg env (num k) 2 := .fst .env
      obtain ⟨v,ev,reps⟩ := ih k.div2 (Nat.binaryRec_decreasing zero)
      obtain ⟨y,work,related⟩ := rec_rel (unitTree := unitTree) ba calls k reps
      exact ⟨y,Eval.positive digit.value (Nat.pos_of_ne_zero zero) (.app .lam
        (.app .self (BitYArithmetic.half digit).value ev) work),related⟩

end BitYPre
