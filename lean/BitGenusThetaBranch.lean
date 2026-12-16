module

public import BitGenusTwoTorsion
public import BitGenusTheta

@[expose] public section

/-! In odd characteristic, the nonzero two-torsion classes are exactly
unordered pairs of distinct ramification points. Count ordered pairs to
recover the six points without a Riemann–Hurwitz assumption. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {G : Type} [AddCommGroup G] (T : Theta G)

abbrev Branch := {x : T.S // T.flip x = x}

theorem sum_flip (x y : T.S) :
    T.sum (T.flip x,T.flip y) = - T.sum (x,y) := by
  change T.c - x.val + (T.c - y.val) - T.c = -(x.val + y.val - T.c)
  abel

def branchSum (z : T.Branch × T.Branch) : Two G :=
  ⟨T.sum (z.1.val,z.2.val), by
    have h := T.sum_flip z.1.val z.2.val
    rw [z.1.property,z.2.property] at h
    exact eq_neg_iff_add_eq_zero.mp h⟩

theorem sum_zero (x y : T.Branch) :
    (T.branchSum (x,y)).val = 0 ↔ y = x := by
  change T.sum (x.val,y.val) = 0 ↔ _
  rw [T.canonical]
  exact (show (y.val = T.flip x.val) ↔ y = x by rw [x.property]; exact Subtype.ext_iff.symm)

theorem branch_pair (a : Two G) (ha : a.val ≠ 0) :
    ∃ x y : T.Branch, x ≠ y ∧ T.branchSum (x,y) = a := by
  obtain ⟨⟨x,y⟩,he⟩ := T.onto a.val
  have ne : T.sum (x,y) ≠ 0 := he ▸ ha
  have eq : T.sum (T.flip x,T.flip y) = T.sum (x,y) := by
    rw [sum_flip,he,← eq_neg_iff_add_eq_zero.mpr a.property]
  rcases T.unique _ _ ne eq with h|h
  · let X : T.Branch := ⟨x,congrArg Prod.fst h⟩
    let Y : T.Branch := ⟨y,congrArg Prod.snd h⟩
    exact ⟨X,Y,fun e => ne ((T.sum_zero X Y).mpr e.symm),Subtype.ext he⟩
  · exact (ne ((T.canonical (x,y)).mpr (congrArg Prod.fst h).symm)).elim

theorem fiber_two (a : Two G) (ha : a.val ≠ 0) :
    Nat.card {z // T.branchSum z = a} = 2 := by
  obtain ⟨x,y,ne,h⟩ := T.branch_pair a ha
  have h' : T.branchSum (y,x) = a := by
    rw [← h]
    exact Subtype.ext (T.abel.symm (x.val,y.val))
  refine Nat.card_eq_two_iff.mpr ⟨⟨(x,y),h⟩,⟨(y,x),h'⟩,?_,Set.eq_univ_of_forall ?_⟩
  · exact fun e => ne (congrArg (fun z : {z // T.branchSum z = a} => z.val.1) e)
  rintro ⟨⟨u,v⟩,e⟩
  have hn : T.sum (x.val,y.val) ≠ 0 := fun he => ha ((congrArg Subtype.val h).symm.trans he)
  have he : T.sum (u.val,v.val) = T.sum (x.val,y.val) := congrArg Subtype.val (e.trans h.symm)
  exact (T.unique _ _ hn he).imp
    (fun q => Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))))
    (fun q => Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst q)) (Subtype.ext (congrArg Prod.snd q))))

def zeroTwo (G : Type) [AddCommGroup G] : Two G := ⟨0,add_zero _⟩

def diagonal : T.Branch ≃ {z // T.branchSum z = zeroTwo G} where
  toFun x := ⟨(x,x),Subtype.ext ((T.sum_zero x x).mpr rfl)⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl
    ((T.sum_zero z.val.1 z.val.2).mp (congrArg Subtype.val z.property)).symm)

theorem finite_branch [Finite (Two G)] : Finite T.Branch := by
  by_cases h : Nonempty T.Branch
  · obtain ⟨x⟩ := h
    apply Finite.of_injective (fun y => T.branchSum (x,y))
    intro y z he
    have e : x.val.val + y.val.val - T.c = x.val.val + z.val.val - T.c :=
      congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext (add_left_cancel (sub_left_inj.mp e)))
  · let : IsEmpty T.Branch := not_nonempty_iff.mp h
    infer_instance

theorem six (size : Nat.card (Two G) = 16) : Nat.card T.Branch = 6 := by
  let : Finite (Two G) := (Nat.card_ne_zero.mp (by rw [size]; decide)).2
  let : Fintype (Two G) := Fintype.ofFinite _
  let : Finite T.Branch := T.finite_branch
  have fibres (a : Two G) : Nat.card {z // T.branchSum z = a} + (if a = zeroTwo G then 2 else 0) =
      2 + (if a = zeroTwo G then Nat.card T.Branch else 0) := by
    by_cases eq : a = zeroTwo G
    · rw [eq,← Nat.card_congr T.diagonal]
      simp [add_comm]
    · rw [T.fiber_two a (fun e => eq (Subtype.ext e))]
      simp [eq]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => fibres a)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← BitGenusDoubleCover.total T.branchSum] at h
  rw [Nat.card_eq_fintype_card] at size
  simp only [Nat.card_prod,Finset.sum_ite_eq',Finset.mem_univ,ite_eq_left,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,size] at h
  nlinarith

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.six
