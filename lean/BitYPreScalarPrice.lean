module

public import BitYPreScalarRel

@[expose] public section

/-! A visit bound for arbitrary valid compiler representations of the dense
points, including their unconstrained record tails. -/
namespace BitYPre

open BitXCode BitYCost GuardedCantorArithmetic

abbrev scalarFramePrice (x b ρ : T) : T := .pair x (.pair b ρ)

def PricedAddition {A : Type*} (R : Rel A) (op : A → A → Result A) (add : T)
    (well : A → Prop) (cost : ℕ) : Prop :=
  ∀ x y u v, R x u → R y v → well x → well y →
    ∃ closure out i j, Call add u closure i ∧ Call closure v out j ∧
      i+j ≤ cost ∧ RResult R (op x y) out

private theorem double_priced {A : Type*} {R : Rel A} {op : A → A → Result A}
    {add baseTree unitTree : T} {well : A → Prop} {base : A} {cost : ℕ}
    (ba : R base baseTree) (b : well base) (calls : PricedAddition R op add well cost)
    (k : ℕ) {r : Result A} {v prior : T} (hr : RResult R r v)
    (valid : ∀ d, r=.ok d → well d) :
    ∃ y, Within scalarDoubleBack (scalarFramePrice v scalarDoubleBack
      (scalarFramePrice prior scalarRecBack (scalarFramePrice (num k) scalarLoop (scalarCap add baseTree unitTree)))) y (cost+40) ∧
      RResult R (r.bind fun d => if k.bodd then op d base else .ok d) y := by
  let env := scalarFramePrice v scalarDoubleBack (scalarFramePrice prior scalarRecBack (scalarFramePrice (num k) scalarLoop (scalarCap add baseTree unitTree)))
  have tag : Within (.fst .arg) env v.left 3 := Within.arg.fst
  cases r with
  | factor d =>
    have eq : v.left = .tag 1 := hr.1
    rw [eq] at tag
    exact ⟨v,(Within.yes tag Within.arg).mono (by omega),hr⟩
  | invalid =>
    have eq : v.left = .tag 2 := hr.1
    rw [eq] at tag
    exact ⟨v,(Within.yes tag Within.arg).mono (by omega),hr⟩
  | ok d =>
    have eq : v.left = .nil := hr.1
    rw [eq] at tag
    let saved := T.snd (.snd .outer)
    let cap := T.snd (.snd saved)
    have current : BitXHeap.Tree.Counted (.fst saved) env (num k) 6 := .fst (.snd (.snd (.snd (.snd .env))))
    have odd : Within (.fst (.fst saved)) env (.bit k.bodd) 7 := by
      rw [← bodd_value]
      exact exact_cost (BitYArithmetic.low current)
    cases seen : k.bodd with
    | false =>
      rw [seen] at odd
      exact ⟨v,(Within.no tag (Within.no odd Within.arg)).mono (by omega),hr⟩
    | true =>
      rw [seen] at odd
      obtain ⟨f,y,i,j,left,right,fee,ok⟩ := calls d base v.right.left baseTree hr.2.1 ba (valid d rfl) b
      have fn : Within (.fst cap) env add 8 := Within.outer.right.right.right.right.left
      have arg : Within (.fst (.snd .arg)) env v.right.left 4 := Within.arg.snd.fst
      have second : Within (.fst (.snd cap)) env baseTree 9 :=
        Within.outer.right.right.right.right.right.left
      exact ⟨y,(Within.no tag (Within.yes odd (right.run (left.run fn arg) second))).mono (by omega),ok⟩

private theorem rec_priced {A : Type*} {R : Rel A} {op : A → A → Result A}
    {add baseTree unitTree : T} {well : A → Prop} {base : A} {cost : ℕ}
    (ba : R base baseTree) (b : well base) (closed : AdditionClosed op well)
    (calls : PricedAddition R op add well cost) (k : ℕ) {r : Result A} {v : T}
    (hr : RResult R r v) (valid : ∀ d, r=.ok d → well d) :
    ∃ y, Within scalarRecBack (scalarFramePrice v scalarRecBack (scalarFramePrice (num k) scalarLoop (scalarCap add baseTree unitTree)))
      y (2*cost+66) ∧ RResult R (r.bind fun x => (op x x).bind fun d => if k.bodd then op d base else .ok d) y := by
  let env := scalarFramePrice v scalarRecBack (scalarFramePrice (num k) scalarLoop (scalarCap add baseTree unitTree))
  have tag : Within (.fst .arg) env v.left 3 := Within.arg.fst
  cases r with
  | factor d =>
    have eq : v.left = .tag 1 := hr.1
    rw [eq] at tag
    exact ⟨v,(Within.yes tag Within.arg).mono (by omega),hr⟩
  | invalid =>
    have eq : v.left = .tag 2 := hr.1
    rw [eq] at tag
    exact ⟨v,(Within.yes tag Within.arg).mono (by omega),hr⟩
  | ok d =>
    have eq : v.left = .nil := hr.1
    rw [eq] at tag
    have hd := valid d rfl
    obtain ⟨f,u,i,j,left,right,fee,ok⟩ := calls d d v.right.left v.right.left hr.2.1 hr.2.1 hd hd
    have fn : Within (.fst (.snd (.snd .outer))) env add 6 := Within.outer.right.right.left
    have arg : Within (.fst (.snd .arg)) env v.right.left 4 := Within.arg.snd.fst
    obtain ⟨y,e,rest⟩ := double_priced (unitTree := unitTree) (prior := v) ba b calls k ok
      (fun dst h => closed d d dst hd hd h)
    exact ⟨y,(Within.no tag (Within.app Within.lam (right.run (left.run fn arg) arg) e)).mono (by omega),rest⟩

theorem scalar_priced {A : Type*} {R : Rel A} {op : A → A → Result A} {add baseTree unitTree : T}
    {well : A → Prop} {unit base : A} {cost : ℕ}
    (ua : RResult R (.ok unit) unitTree) (ba : R base baseTree) (u : well unit) (b : well base)
    (closed : AdditionClosed op well) (calls : PricedAddition R op add well cost) (k : ℕ) :
    ∃ y, Within scalarLoop (scalarFramePrice (num k) scalarLoop (scalarCap add baseTree unitTree)) y (scalarLoopCost k cost) ∧
      RResult R (scalarResult op unit base k) y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scalarResult]
    by_cases zero : k=0
    · subst k
      rw [ite_eq_left rfl,num_zero]
      exact ⟨unitTree,(Within.no (b := .app (.lam scalarRecBack) (.app .self (.snd .arg)))
        Within.arg Within.outer.right.right).mono (by simp [scalarLoopCost]),ua⟩
    · rw [ite_eq_right zero]
      let env := scalarFramePrice (num k) scalarLoop (scalarCap add baseTree unitTree)
      have digit : BitXHeap.Tree.Counted .arg env (num k) 2 := .fst .env
      obtain ⟨v,ev,reps⟩ := ih k.div2 (Nat.binaryRec_decreasing zero)
      obtain ⟨y,work,related⟩ := rec_priced (unitTree := unitTree) ba b closed calls k reps
        (fun d hit => scalarResult_closed closed u b k.div2 hit)
      refine ⟨y,?_,related⟩
      have path := Within.positive (a := .snd (.snd .outer)) (exact_cost digit) (Nat.pos_of_ne_zero zero)
        (Within.app Within.lam (Within.app Within.self (exact_cost (BitYArithmetic.half digit)) ev) work)
      exact path.mono (by
        unfold scalarLoopCost
        rw [Nat.div2_val,BitYArithmetic.half_size (Nat.pos_of_ne_zero zero),Nat.add_mul,one_mul]
        omega)

end BitYPre
