module

public import MainInternalChildLoop

@[expose] public section

/-! Astra 6.2. The stopped-list mass and the product word used by the
depth-first interpreter have the same exact finite counts. Unused
coordinates in a request family do not change the exposed marginal. -/
noncomputable section
namespace MainInternalFreshTape
open Finset BigOperators FifthPrintedStoppedSource MainInternalChildLoop
open scoped Classical

def toList {C : Type*} : ∀m,Tape C m→List C
  | 0, _ => []
  | m+1, (x,xs) => x::toList m xs

theorem toListLength {C : Type*} : ∀m (t : Tape C m),(toList m t).length=m
  | 0, _ => rfl
  | m+1, (_,xs) => congrArg Nat.succ (toListLength m xs)

private theorem massMap {C D : Type*} (l : List C) (g : C→D) (f : D→ℕ) :
    CommonField.mass (l.map g) f=CommonField.mass l (fun a=>f (g a)) := by
  induction l <;> simp [CommonField.mass, *]

private theorem massAppend {C : Type*} (s t : List C) (f : C→ℕ) :
    CommonField.mass (s++t) f=CommonField.mass s f+CommonField.mass t f := by
  induction s <;> simp [CommonField.mass, Nat.add_assoc, *]

private theorem massJoin {C : Type*} (l : List (List C)) (f : C→ℕ) :
    CommonField.mass l.flatten f=CommonField.mass l (fun a=>CommonField.mass a f) := by
  induction l <;> simp [CommonField.mass, massAppend, *]

private theorem massFin {C : Type*} [Fintype C] (f : C→ℕ) :
    CommonField.mass (univ : Finset C).toList f=∑ c,f c := by
  have h (l : List C) : CommonField.mass l f=(l.map f).sum := by
    induction l <;> simp [CommonField.mass, *]
  rw [h,Finset.sum_map_toList]

theorem wordMass {C : Type*} [Fintype C] : ∀ m (f : List C→ℕ),
    (∑ t : Tape C m,f (toList m t))=CommonField.mass (tapes (univ : Finset C).toList m) f := by
  intro m
  induction m with
  | zero =>
    intro f
    change (∑ _ : PUnit, f [])=CommonField.mass [[]] f
    rw [Fintype.sum_unique]
    simp [CommonField.mass]
  | succ m ih =>
    intro f
    change (∑t : C×Tape C m,f (t.1::toList m t.2)) = _
    rw [←Finset.univ_product_univ,Finset.sum_product]
    simp only [tapes,massJoin,massMap,massFin]
    exact sum_congr rfl (fun c _=>ih (fun rest=>f (c::rest)))

theorem wordFailures {C : Type*} [Fintype C] (m : ℕ) (fails : List C→Bool) :
    ((univ : Finset (Tape C m)).filter (fun t=>fails (toList m t)=true)).card=
      CommonField.mass (tapes (univ : Finset C).toList m) (fun r=>CommonField.flag (fails r)) := by
  rw [←wordMass]
  simp only [Finset.card_filter,CommonField.flag]

theorem wordCard {C : Type*} [Fintype C] (m : ℕ) :
    Fintype.card (Tape C m)=(tapes (univ : Finset C).toList m).length := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,CommonField.constMass]
    using (wordMass m (C:=C) (fun _=>1))

theorem fstPrice {A B : Type*} [Fintype A] [Fintype B] (scale : ℕ) (P : A→Prop) [DecidablePred P]
    (price : scale*((univ : Finset A).filter P).card≤Fintype.card A) :
    scale*((univ : Finset (A×B)).filter (fun t=>P t.1)).card≤Fintype.card (A×B) := by
  have eq : ((univ : Finset (A×B)).filter (fun t=>P t.1))=(univ.filter P)×ˢ(univ : Finset B) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  rw [eq,card_product,card_univ,Fintype.card_prod,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ price

theorem sndPrice {A B : Type*} [Fintype A] [Fintype B] (scale : ℕ) (P : B→Prop) [DecidablePred P]
    (price : scale*((univ : Finset B).filter P).card≤Fintype.card B) :
    scale*((univ : Finset (A×B)).filter (fun t=>P t.2)).card≤Fintype.card (A×B) := by
  have eq : ((univ : Finset (A×B)).filter (fun t=>P t.2))=(univ : Finset A)×ˢ(univ.filter P) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_product]
  rw [eq,card_product,card_univ,Fintype.card_prod,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ price

theorem coordinatePrice {I : Type*} [Fintype I] {A : I→Type*} [∀i,Fintype (A i)]
    (i : I) (scale : ℕ) (P : A i→Prop) [DecidablePred P]
    (price : scale*((univ : Finset (A i)).filter P).card≤Fintype.card (A i)) :
    scale*((univ : Finset ((j : I)→A j)).filter (fun t=>P (t i))).card≤Fintype.card ((j : I)→A j) := by
  let E := Equiv.piSplitAt i A
  let B := (j : {j // j≠i})→A j
  have mapped : ((univ : Finset ((j : I)→A j)).filter (fun t=>P (t i))).map E.toEmbedding=
      (univ : Finset (A i×B)).filter (fun t=>P t.1) := by
    ext t
    constructor
    · intro ht
      obtain ⟨v,hv,eq⟩:=mem_map.mp ht
      exact mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp hv).2⟩
    · intro ht
      refine mem_map.mpr ⟨E.symm t,mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply t⟩
      have eq := congrArg Prod.fst (E.apply_symm_apply t)
      change (E.symm t) i=t.1 at eq
      exact eq.symm ▸ (mem_filter.mp ht).2
  rw [Fintype.card_congr E,←Finset.card_map E.toEmbedding,mapped]
  exact fstPrice scale P price

end MainInternalFreshTape
#print axioms MainInternalFreshTape.wordFailures
#print axioms MainInternalFreshTape.coordinatePrice
