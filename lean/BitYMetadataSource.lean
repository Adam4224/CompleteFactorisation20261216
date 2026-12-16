module

public import BitYMetadataOrder
public import BitYMetadataNat

@[expose] public section

/-! The coefficient oracle receives only indices in its actual finite domain.
The polynomial scale includes the lookup cost and the returned bit width. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible BitIntegerProbeCursor

structure Source where
  N : ℕ
  n : ℕ
  F : FieldIncidences.Form (n+2)
  w : ℕ
  fn : T
  K : ℕ
  B : ℕ
  cost : ∀ i, Call fn (num i.val) (integer (F i)) K
  bound : ∀ i, (F i).natAbs.size ≤ B

def weight (s : Source) := s.N.size+s.n+s.w.size+s.B+s.K
def input (s : Source) := T.pair (num s.N) (.pair (num s.n) (.pair s.fn (num s.w)))

theorem small_n : Small weight Source.n :=
  Small.scale.mono (by intro s; unfold weight; omega)

theorem arg_N : Num input weight Source.N :=
  ⟨Small.scale.mono (by intro s; unfold weight; omega),Fast.left
    (y:=fun s => .pair (num s.n) (.pair s.fn (num s.w))) Fast.input⟩

theorem arg_n : Num input weight Source.n :=
  Num.of_small small_n (Fast.left (y:=fun s => .pair s.fn (num s.w))
    (Fast.right (x:=fun s => num s.N) Fast.input))

theorem arg_w : Num input weight Source.w :=
  ⟨Small.scale.mono (by intro s; unfold weight; omega),
    Fast.right (x:=Source.fn) (Fast.right (x:=fun s => num s.n)
      (Fast.right (x:=fun s => num s.N) Fast.input))⟩

theorem arg_fn : Fast input weight Source.fn :=
  Fast.left (y:=fun s => num s.w) (Fast.right (x:=fun s => num s.n)
    (Fast.right (x:=fun s => num s.N) Fast.input))

theorem coeff {U : Type} {e : U → T} {i : U → ℕ} (r : U → Source)
    (base : Fast e (fun u => weight (r u)) (fun u => input (r u)))
    (idx : Num e (fun u => weight (r u)) i) :
    Signed e (fun u => weight (r u)) (fun u => coefficient (r u).F (i u)) := by
  refine ⟨Small.scale.mono ?_,?_⟩
  · intro u
    unfold coefficient
    split
    · exact ((r u).bound _).trans (by unfold weight; omega)
    · simp
  obtain ⟨p,_,hp,ep⟩ := idx.fast
  obtain ⟨q,_,hq,eq⟩ := (((arg_n.bind r base).add (.const 2)).add (.const 1)).fast
  obtain ⟨z,_,hz,ez⟩ := Fast.bind r base arg_fn
  have fee := ((hp.add hq).add ((Small.const 38).mul idx.width)).add (.const 37)
  refine ⟨.branch (.app (.app ltCode p) q) (.literal (integer 0)) (.app z p),_,
    (((fee.add hz).add hp).add Small.scale).add (.const 2),?_⟩
  intro u c
  obtain ⟨_,hx,ex⟩ := ep u c
  obtain ⟨_,hy,ey⟩ := eq u c
  obtain ⟨_,ht,et⟩ := BitYArithmetic.lt_counted ex ey
  dsimp only [coefficient]
  by_cases h : i u < (r u).n+2+1
  · rw [dite_eq_left h]
    rw [decide_eq_true h] at et
    have lk := ((r u).cost ⟨i u,h⟩).run (ez u c) (exact_cost ex)
    exact (Within.yes (exact_cost et) lk).mono (by unfold weight; omega)
  · rw [dite_eq_right h]
    rw [decide_eq_false h] at et
    exact (Within.no (exact_cost et) .literal).mono (by omega)

theorem leading : Signed input weight (fun s => s.F (Fin.last (s.n+2))) :=
  (coeff id Fast.input (arg_n.add (.const 2))).eq (by
    intro s
    exact dite_eq_left (Nat.lt_succ_self _))

theorem low_vec : Vec input weight (fun s => low s.n s.F) := by
  let d := fun s : Source => s.n+2
  let r := fun u : Index d => u.1
  have b := elemBase input d weight
  have i := elemI input (small_n.add (.const 2))
  have a := coeff r b i
  have p := (leading.bind r b).pow (((arg_n.bind r b).add (.const 1)).sub i)
    (((small_n.add (.const 1)).pull r).mono (fun _ => Nat.sub_le _ _))
  unfold low
  apply Vec.ofFn (arg_n.add (.const 2)) (small_n.add (.const 2))
  apply (a.mul p).eq
  intro u
  dsimp only [r,coefficient]
  rw [dite_eq_left (Nat.lt_succ_of_lt u.2.isLt)]
  rfl

theorem coeff_sum : Num input weight
    (fun s => (List.ofFn fun i : Fin (s.n+2+1) => (s.F i).natAbs).sum) := by
  let d := fun s : Source => s.n+2+1
  let r := fun u : Index d => u.1
  have b := elemBase input d weight
  have i := elemI input (small_n.add (.const 3))
  have a := BitYMetadata.cast (coeff r b i).abs
  have v : Vec input weight
      (fun s => List.ofFn (fun i : Fin (s.n+2+1) => ((s.F i).natAbs:ℤ))) := by
    apply Vec.ofFn (arg_n.add (.const 3)) (small_n.add (.const 3))
    apply a.eq
    intro u
    dsimp only [r,coefficient]
    rw [dite_eq_left u.2.isLt]
  apply v.sum.abs.eq
  intro s
  simp only [List.sum_ofFn,← Nat.cast_sum,Int.natAbs_natCast]

theorem order : Signed input weight (fun s =>
    determinant (low s.n s.F).length (orderMatrix (low s.n s.F))) := by
  apply low_vec.orderDet
  · exact (arg_n.add (.const 2)).eq (fun s => List.length_ofFn.symm)
  · intro s
    rw [low,List.length_ofFn]
    omega

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.order
