module

public import AuxiliaryExecutedFrame

@[expose] public section

/-! Astra 6.2. The exact two exceptional subsets for actual stopped
returns. The second pays the reached algebraic report and the genuine
completed-child predicate on the same block. -/
noncomputable section
namespace AuxiliaryLiteralGateLaw
open Finset BigOperators FifthPrintedStoppedSource MainInternalChildLoop
open FifthOwnRawSearch (ranks rankHit)
open FifthPrintedGateWiring (Report accepts rawChecks globalFactor misses paid)
open RoutedSourceTransaction (Code call children trial)
open scoped Classical
set_option maxRecDepth 17000
set_option maxHeartbeats 5200000

private theorem nestedPrice {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (bag : A→B→Finset C) (k : ℕ)
    (bound : ∀a b,k*(bag a b).card≤Fintype.card C) :
    k*((univ : Finset (A×(B×C))).filter (fun u=>u.2.2∈bag u.1 u.2.1)).card≤
      Fintype.card (A×(B×C)) := by
  have count :
      ((univ : Finset (A×(B×C))).filter (fun u=>u.2.2∈bag u.1 u.2.1)).card =
        ∑a : A,∑b : B,(bag a b).card := by
    have outer := MainInternalChildLoop.cardByFibre (C:=A) (T:=B×C) (fun a u=>u.2∈bag a u.1)
    refine Eq.trans ?_ (outer.trans ?_)
    · congr 1
      ext u
      simp only [mem_filter]
    · apply sum_congr rfl
      intro a _
      have inner := MainInternalChildLoop.cardByFibre (C:=B) (T:=C) (fun b z=>z∈bag a b)
      refine Eq.trans ?_ (inner.trans ?_)
      · rfl
      · apply sum_congr rfl
        intro b _
        apply congrArg Finset.card
        ext u
        simp only [mem_filter,mem_univ,true_and]
  rw [count,mul_sum,Fintype.card_prod,Fintype.card_prod]
  have each (a : A) : k*∑ b : B,(bag a b).card≤Fintype.card B*Fintype.card C := by
    rw [mul_sum]
    exact (sum_le_sum (s:=univ) (fun b _=>bound a b)).trans_eq (by simp)
  exact (sum_le_sum (s:=univ) (fun a _=>each a)).trans_eq (by simp)

private theorem algPadded {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (bag : A→Finset B) (k : ℕ) (bound : ∀a,k*(bag a).card≤Fintype.card B) :
    k*((univ : Finset (A×(B×C))).filter (fun u=>u.2.1∈bag u.1)).card≤
      Fintype.card (A×(B×C)) := by
  have count :
      ((univ : Finset (A×(B×C))).filter (fun u=>u.2.1∈bag u.1)).card =
        ∑a : A,(bag a).card*Fintype.card C := by
    have outer := MainInternalChildLoop.cardByFibre (C:=A) (T:=B×C) (fun a u=>u.1∈bag a)
    refine Eq.trans ?_ (outer.trans ?_)
    · congr 1
      ext u
      simp only [mem_filter]
    · apply sum_congr rfl
      intro a _
      calc
        _ = (bag a ×ˢ (univ : Finset C)).card := by
          apply congrArg Finset.card
          ext u
          simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
        _ = _ := by rw [card_product,card_univ]
  rw [count,mul_sum,Fintype.card_prod,Fintype.card_prod]
  have each (a : A) : k*((bag a).card*Fintype.card C)≤Fintype.card B*Fintype.card C := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (bound a)
  exact (sum_le_sum (s:=univ) (fun a _=>each a)).trans_eq (by simp)

theorem actual {N p y Y : ℕ} {D P Z K : Finset Point} {a b : Point→ℕ}
    {GR GA C : Type} [Fintype GR] [Fintype GA] [Fintype C]
    (S : Code N p y Y D a b Unit GR GA C)
    (supportR : ∀v∈D,rawChecks v → ∀fs,accepts y (a v) fs → v∈P)
    (supportA : ∀v∈P,∀fs,accepts Y (b v) fs → v∈Z)
    (cleanRaw : ∀v∈K,rawChecks v)
    (rNone : ∀v g,globalFactor N (S.rational () v g)=none)
    (aNone : ∀v g k,globalFactor N (S.algebraic () v g k)=none)
    (rPrice : ∀v∈K,16*(misses N y (a v) (S.rational () v)).card≤Fintype.card GR)
    (aPrice : ∀v∈K,∀g,32*(misses N Y (b v) (S.algebraic () v g)).card≤Fintype.card GA)
    (cPrice : ∀v∈K,∀g j,accepts Y (b v) (S.algebraic () v g j).factors →
      32*((univ : Finset C).filter (fun z=>(children S () v g j z).2.failedFlag=true)).card≤Fintype.card C) :
    Gates D P Z K (observe N D ∅ (call S)) := by
  have boundary : Gates D P Z K (observe N D K (call S)) := by
    refine MainRoutedGate.rankGates D P Z K N y Y a b supportR supportA cleanRaw
      S.rational (fun h v g (u : GA×C)=>S.algebraic h v g u.1)
      (fun h v g (u : GA×C)=>RoutedSourceTransaction.finish S h v g u.1 u.2)
      (fun h v mem=>by cases h; exact rPrice v mem) ?_
    intro h v g mem _ _
    cases h
    let Miss := misses N Y (b v) (S.algebraic () v g)
    have padded : misses N Y (b v) (fun u : GA×C=>S.algebraic () v g u.1)=Miss ×ˢ univ := by
      ext u
      simp only [Miss,misses,mem_filter,mem_univ,true_and,mem_product,and_true]
    rw [padded,card_product,card_univ,Fintype.card_prod,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.mul_le_mul_right _ (by decide : 16≤32)) (aPrice v mem g))
  refine ⟨boundary.invoked,boundary.verified,boundary.inOrder,?_⟩
  intro h k hk
  cases h
  obtain ⟨v,hv,decode⟩ := (mem_filter.mp hk).2
  let R := misses N y (a v) (S.rational () v)
  let A := fun g => misses N Y (b v) (S.algebraic () v g)
  let Cbad := fun g j => if accepts Y (b v) (S.algebraic () v g j).factors then
    (univ : Finset C).filter (fun z=>(children S () v g j z).2.failedFlag=true) else ∅
  let BA := (univ : Finset (GR×(GA×C))).filter (fun u=>u.2.1∈A u.1)
  let BC := (univ : Finset (GR×(GA×C))).filter (fun u=>u.2.2∈Cbad u.1 u.2.1)
  have first : 16*(R ×ˢ (univ : Finset (GA×C))).card≤Fintype.card (GR×(GA×C)) := by
    simpa only [card_product,card_univ,Fintype.card_prod,Nat.mul_assoc] using
      Nat.mul_le_mul_right (Fintype.card (GA×C)) (rPrice v hv)
  have second : 32*BA.card≤Fintype.card (GR×(GA×C)) := algPadded A 32 (aPrice v hv)
  have last : 32*BC.card≤Fintype.card (GR×(GA×C)) := by
    apply nestedPrice Cbad 32
    intro g j
    dsimp only [Cbad]
    split
    · exact cPrice v hv g j ‹_›
    · simp
  have sumBound := card_union_le BA BC
  have combined : 16*(BA∪BC).card≤Fintype.card (GR×(GA×C)) := by omega
  refine ⟨R ×ˢ univ,BA∪BC,first,combined,?_⟩
  intro u nr nb
  have nr' : u.1∉R := fun hr=>nr (mem_product.mpr ⟨hr,mem_univ _⟩)
  have na' : u.2.1∉A u.1 := fun ha=>nb (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha⟩))
  have nc' : u.2.2∉Cbad u.1 u.2.1 :=
    fun hc=>nb (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc⟩))
  have rat : accepts y (a v) (S.rational () v u.1).factors := by
    have h : paid N y (a v) (S.rational () v u.1) := by
      by_contra! miss
      exact nr' (mem_filter.mpr ⟨mem_univ _,miss⟩)
    exact h.resolve_left (not_not_intro (rNone v u.1))
  have alg : accepts Y (b v) (S.algebraic () v u.1 u.2.1).factors := by
    have h : paid N Y (b v) (S.algebraic () v u.1 u.2.1) := by
      by_contra! miss
      exact na' (mem_filter.mpr ⟨mem_univ _,miss⟩)
    exact h.resolve_left (not_not_intro (aNone v u.1 u.2.1))
  have completed : (children S () v u.1 u.2.1 u.2.2).2.failedFlag=false := by
    apply Bool.eq_false_of_not_eq_true
    intro ff
    apply nc'
    simp only [Cbad,if_pos alg,mem_filter,mem_univ,true_and]
    exact ff
  have view : call S () (k,u)=⟨none,true,true,true⟩ := by
    rw [←RoutedSourceTransaction.trialView]
    unfold trial
    rw [decode]
    have raw := cleanRaw v hv
    have r0 : ¬globalFactor N (S.rational () v u.1)≠none := not_not_intro (rNone v u.1)
    have a0 : ¬globalFactor N (S.algebraic () v u.1 u.2.1)≠none := not_not_intro (aNone v u.1 u.2.1)
    simp only [Option.elim,FifthRecursiveSourceTransaction.point,if_pos raw,dif_neg r0,if_pos rat,
      dif_neg a0,if_pos alg,FifthRecursiveSourceExecution.sourceCommitFlag]
    exact congrArg (fun f : Bool=>(⟨none,true,true,!f⟩ : Attempt)) completed
  exact (observeWin N D ∅ (call S) () (k,u)).mpr (Or.inr ⟨by rw [view],Or.inr (by rw [view])⟩)

end AuxiliaryLiteralGateLaw
#print axioms AuxiliaryLiteralGateLaw.actual
