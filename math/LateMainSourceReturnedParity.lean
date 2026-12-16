module

public import LateMainSourceReturned
public import FifthSourcePublicRow

@[expose] public section

/-! Astra 6.2. The true source report and the actual completed child
words cancel every above-base good ideal column. -/
noncomputable section
namespace LateMainSourceReturnedParity
open FifthWindowCase FifthIncoming
open FieldIncidences (Point)
open NativeLateMainSchedule (childCeiling)
open LateMainSourceSearch (Address code run)
open LateMainSourceReturned (Block)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome ordered orderedEntry)
open FifthSourceIncidence (pointSlope)
open MainWordIdealParity (word atom cancelChildren)
open scoped Classical
set_option maxHeartbeats 10500000
set_option maxRecDepth 25000

def Boundary {N : ℕ} (base cap : ℕ) (fieldBad : ℤ) {C : Type}
    (descend : ∀l : ℕ,ZMod l→C→Outcome N Word) : Prop :=
  ∀(v : Point) (l : ℕ) (bits : C) (W : Word),
    l.Prime → base<l → l≤cap → descend l (pointSlope l v) bits=.row W →
    ∀(q : ℕ),q.Prime → base<q → ¬(q:ℤ)∣fieldBad → ∀s : ZMod q,
      word W q s=if l=q ∧ pointSlope q v=s then 1 else 0

private theorem zip {A B : Type*} {P Q : A→B→Prop} {xs : List A} {ys : List B}
    (rows : List.Forall₂ P xs ys) (step : ∀a∈xs,∀b,P a b→Q a b) : List.Forall₂ Q xs ys := by
  induction rows with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (step _ (List.mem_cons_self) _ h)
      (ih (fun a ha b h=>step a (List.mem_cons_of_mem _ ha) b h))

theorem trial {k N n : ℕ} (i : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Type}
    (descend : ∀l : ℕ,ZMod l→C→Outcome N Word)
    (known : Boundary (LatePrivateCutoffs.base k N) (childCeiling k N i) fieldBad descend)
    (bits : Block k N i p Q r C) (W : Word)
    (returned : (RoutedSourceTransaction.trial (code k N i n p Q r f xs fieldBad descend) () bits).outcome=.row W) :
    ∀q : ℕ,q.Prime → LatePrivateCutoffs.base k N<q → ¬(q:ℤ)∣fieldBad → ∀s : ZMod q,
      word W q s=0 := by
  let S:=code k N i n p Q r f xs fieldBad descend
  obtain ⟨v,ws,_,_,_,verified,completed,shape⟩:=RoutedSourceSignedProduct.reached S () bits W returned
  let fs:=(S.algebraic () v bits.2.1 bits.2.2.1).factors
  let base:=LatePrivateCutoffs.base k N
  let qs:=ordered base fieldBad fs
  let go := fun (_ : Unit) l (b : C)=>((),descend l (pointSlope l v) b)
  have result : (MainInternalChildLoop.run go (N.size+1) qs bits.2.2.2 ()).2=.row ws := completed
  have tr := MainReturnedWord.childRows go (N.size+1) qs bits.2.2.2 () ws result
  intro q pr above clean s
  have parity : List.Forall₂ (fun l w=>word w q s=if l=q ∧ pointSlope q v=s then 1 else 0) qs ws := by
    refine zip tr ?_
    intro l hl w seen
    obtain ⟨_,b,h⟩:=seen
    obtain ⟨lo,_,e,entry⟩:=orderedEntry hl
    obtain ⟨pl,cap,_⟩:=verified.2.1 (l,e) entry
    exact known v l b w pl lo cap h q pr above clean s
  rw [shape]
  simp only [word,List.map_cons,List.sum_cons,atom]
  exact cancelChildren base q fieldBad v fs s above clean ws parity

theorem actual {k N n : ℕ} (i : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) {C : Type}
    (descend : ∀l : ℕ,ZMod l→C→Outcome N Word)
    (known : Boundary (LatePrivateCutoffs.base k N) (childCeiling k N i) fieldBad descend)
    (bits : Address k N i p Q r C) (W : Word)
    (returned : run k N i n p Q r f xs fieldBad descend bits=.row W) :
    ∀q : ℕ,q.Prime → LatePrivateCutoffs.base k N<q → ¬(q:ℤ)∣fieldBad → ∀s : ZMod q,
      word W q s=0 := by
  unfold run RoutedSourceTransaction.run RoutedSourceTransaction.search at returned
  obtain ⟨h,b,_,row⟩:=RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ returned
  cases h
  exact trial i p Q r f xs fieldBad descend known b W row

end LateMainSourceReturnedParity
set_option linter.hashCommand false in
#print axioms LateMainSourceReturnedParity.actual
