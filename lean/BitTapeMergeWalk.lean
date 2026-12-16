module

public import BitTapeMergePass
public import BitTapeMergeRewind
public import SparseSequentialJoin

@[expose] public section

/-! Full merge with the history and output rewind allowance explicit.
No ordering hypothesis is needed to implement the source algorithm. -/
namespace BitTape.Merge
set_option autoImplicit false
set_option maxRecDepth 4096
variable {e x a b o y : List Cell}

open SparseSequentialJoin (merge)
set_option maxHeartbeats 1200000

def support (w : ℕ) (es : List (ℕ×ℕ)) :=
  output w (es.map (fun e => (e.1,low e.2 w)))

def perRound (w B : ℕ) := 10*(w+B)+30

theorem support_cons (i d w : ℕ) (es : List (ℕ×ℕ)) :
    support w ((i,d)::es)=edge w i d ++ support w es := rfl

theorem out_cons (w : ℕ) (x : Row) (xs : List Row) :
    output w (x::xs)=ready w x ++ output w xs := rfl

theorem in_cons (w : ℕ) (x : Row) (xs : List Row) :
    input w (x::xs)=incoming w x ++ input w xs := rfl

theorem edge_length (w i d : ℕ) : (edge w i d).length=2*w+3 := by
  rw [edge,ready,length_stage]
  simp only [low_length]
  omega

theorem length_ready (w j : ℕ) (z : List Bool) :
    (ready w (j,z)).length=w+z.length+3 := by
  rw [ready,length_stage,Nat.zero_add]

theorem length_incoming (w j : ℕ) (z : List Bool) :
    (incoming w (j,z)).length=w+z.length+3 := by
  rw [incoming,length_stage]
  rfl

theorem empty_run {w B fuel : ℕ} {es : List (ℕ×ℕ)} {xs : List Row}
    (stop : es=[] ∨ xs=[]) :
    Runs rule .start (bank (support w es) (output w xs) a b o [])
      .done (setup (a.reverse++support w es) (b.reverse++output w xs)
        (o.reverse++input w (merge fuel es xs)))
      (a.length+b.length+o.length+4+fuel*perRound w B) := by
  have eq : merge fuel es xs = [] := by
    rcases stop with rfl|rfl
    · cases fuel <;> rfl
    cases fuel <;> cases es <;> rfl
  have h : support w es=[] ∨ output w xs=[] := by
    rcases stop with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  rw [eq]
  exact (rewind_run _ _ a b o [] h).mono (Nat.le_add_right _ _)

theorem walk {w B fuel : ℕ} {es : List (ℕ×ℕ)} {xs : List Row}
    (room : es.length+xs.length≤fuel)
    (edges : ∀ e∈es, e.1<2^w) (values : ∀ x∈xs, x.1<2^w ∧ x.2.length≤B)
    (a b o : List Cell) :
    Runs rule .start (bank (support w es) (output w xs) a b o [])
      .done (setup (a.reverse++support w es) (b.reverse++output w xs)
        (o.reverse++input w (merge fuel es xs)))
      (a.length+b.length+o.length+4+fuel*perRound w B) := by
  induction fuel generalizing es xs a b o with
  | zero => exact empty_run (.inl (List.length_eq_zero_iff.mp (by omega)))
  | succ fuel ih =>
    cases es with
    | nil => exact empty_run (.inl rfl)
    | cons e es =>
      cases xs with
      | nil => exact empty_run (.inr rfl)
      | cons x xs =>
        obtain ⟨i,d⟩ := e
        obtain ⟨j,z⟩ := x
        have hi : i<2^w := edges _ List.mem_cons_self
        have hj : j<2^w := (values _ List.mem_cons_self).1
        have small : z.length≤B := (values _ List.mem_cons_self).2
        have restE := fun e h => edges e (List.mem_cons_of_mem _ h)
        have restX := fun x h => values x (List.mem_cons_of_mem _ h)
        simp only [List.length_cons] at room
        rw [merge]
        dsimp only
        by_cases l : i<j
        · rw [ite_eq_left l]
          have rec' := ih (es:=es) (xs:=(j,z)::xs) (by simp only [List.length_cons]; omega)
            restE values ((edge w i d).reverse++a) b o
          have step := lower_pass hi hj l d z (support w es) (output w xs) a b o []
          simp only [out_cons,List.reverse_append,List.reverse_reverse,List.append_assoc] at rec'
          simp only [support_cons,out_cons]
          exact (step.trans rec').mono (by
            rw [List.length_append,List.length_reverse,edge_length,Nat.succ_mul fuel]
            unfold perRound
            omega)
        rw [ite_eq_right l]
        by_cases g : j < i
        · rw [ite_eq_left g]
          have rec' := ih (es:=(i,d)::es) (xs:=xs) (by simp only [List.length_cons]; omega)
            edges restX a ((ready w (j,z)).reverse++b) o
          have step := higher_pass hi hj g d z (support w es) (output w xs) a b o []
          simp only [support_cons,List.reverse_append,List.reverse_reverse,List.append_assoc] at rec'
          simp only [support_cons,out_cons]
          exact (step.trans rec').mono (by
            rw [List.length_append,List.length_reverse,length_ready,Nat.succ_mul fuel]
            unfold perRound
            omega)
        rw [ite_eq_right g]
        have eq : j=i := by omega
        subst j
        have rec' := ih (es:=es) (xs:=(i,z)::xs) (by simp only [List.length_cons]; omega)
          restE values ((edge w i d).reverse++a) b ((incoming w (d,z)).reverse++o)
        have step := same_pass hi d z (support w es) (output w xs) a b o []
        simp only [out_cons,List.reverse_append,List.reverse_reverse,List.append_assoc] at rec'
        simp only [support_cons,out_cons,in_cons]
        exact (step.trans rec').mono (by
          simp only [List.length_append,List.length_reverse,edge_length,length_incoming,Nat.succ_mul fuel]
          unfold perRound
          omega)

end BitTape.Merge
#print axioms BitTape.Merge.walk
