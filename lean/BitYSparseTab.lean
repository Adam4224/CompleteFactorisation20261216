module

public import BitYSparseCollect

@[expose] public section

/-! One callback per index. The work bound uses the sum of callback
costs, so a single long row cannot inflate the price of other rows. -/
namespace BitYSparseCode
open BitXCode BitYCost BitXHeap.Tree
open BitYTrie (Tabulated generate_call fromListCode from_list_counted listOfFnCode)
open BitSparseIndexed (tabulate)
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000

variable {α : Type} {R : Rel α} {n i B : ℕ} {f : Fin n→α} {work C : Fin n→ℕ}
  {p q ρ : T}

def finish : T := receipt (.mk (.app fromListCode (.fst .arg)) (.literal .nil)) (.snd .arg)

def tab (n body : T) : T :=
  .app (.lam finish) (.app (.lam collect) (.app (.app listOfFnCode n) (.lam body)))

def tabCost (n B : ℕ) := n*(15*n.size+40)+n*collectStep B+n*(56*n.size+64)+80

theorem tab_eval (hn : Within p ρ (num n) i)
    (h : ∀ k : Fin n, ∃ t,Within q (.pair (num k.val) (.pair q ρ))
       (paid t (work k)) (C k) ∧ R (f k) t)
    (ok : (∑ k,work k)+4*n≤B) :
    ∃ z,Within (tab p q) ρ (paid z ((∑ k,work k)+4*n))
      (i+(∑ k,C k)+tabCost n B) ∧ RT n R (tabulate f) z := by
  let D := fun j=>if h : j<n then C ⟨j,h⟩ else 0
  let rows := fun k=>(f k,work k)
  have e : Tabulated (Cell R) rows (.pair q ρ) D := by
    intro k
    obtain ⟨t,⟨c,le,ev⟩,r⟩ := h k
    exact ⟨_,q,ρ,c,rfl,ev,⟨t,rfl,r⟩,by simpa only [D,dite_eq_left k.isLt] using le⟩
  have sum : (∑ j ∈ Finset.range n,D j)=∑ k,C k := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _=>by simp only [D,dite_eq_left k.isLt]
  obtain ⟨x,c,ex,hx,le⟩ := generate_call e (.app (.lam BitYTrie.generateBody)
    (.mk (index 1) (.literal .nil))) (.pair (.lam BitYTrie.generateCall) ρ)
  rw [sum] at le
  have list : Within (.app (.app listOfFnCode p) (.lam q)) ρ x (1+i+1+1+1+c+1) :=
    (Within.lam.app hn .lam).app .lam (exact_cost ex)
  have bill : total (List.ofFn rows)=(∑ k,work k)+4*n := by
    rw [total,List.map_ofFn,List.length_ofFn,List.sum_ofFn]
    rfl
  obtain ⟨y,ey,hy⟩ := collect_eval hx (bill.le.trans ok) ρ
  rw [List.length_ofFn,bill] at ey
  rw [List.map_ofFn] at hy
  change RL R (List.ofFn f) y at hy
  have input := Within.lam.app list ey
  let env := T.pair (.pair y (num ((∑ k,work k)+4*n))) (.pair finish ρ)
  have access : Counted (.fst .arg) env y 3 := .fst (.fst .env)
  obtain ⟨a,d,ea,ha,da⟩ := from_list_counted hy access
  rw [List.length_ofFn] at da
  rw [←Array.toList_ofFn,Array.toArray_toList] at ha
  have charge : Within (.snd .arg) env (num ((∑ k,work k)+4*n)) 3 := Within.arg.right
  have z := paid_eval ((exact_cost ea).mk (Within.literal (y:=.nil))) charge
  exact ⟨_,(Within.lam.app input z).mono (by unfold tabCost; omega),ha,rfl,trivial⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.tab_eval
