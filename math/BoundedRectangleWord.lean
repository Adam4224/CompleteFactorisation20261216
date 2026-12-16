module

public import BoundedNativeWord

@[expose] public section

/-! Astra 6.2. Explicit fair-bit horizons for the actual rectangle
label, three carried factor lists, and the accepted offset. -/
noncomputable section
namespace BoundedRectangleWord
open BoundedNativeWord FairCursorLaw
open KalaiBinaryClassCursor (Limits FactorList label rectangles index factored legal)
open KalaiDyadicProposal (labels bandUpper)
set_option maxHeartbeats 10000000

def labelBudget (K b : ℕ) : ℕ := b*Nat.clog 2 (labels K).card

def rectangleBudget (K : ℕ) (L : Limits) : ℕ :=
  L.blocks*(3*L.inner*(L.chain+1)*(K+1)+(K+1))

private theorem bind_local (p : KalaiBinaryClassCursor.Cursor α)
    (f : α→KalaiBinaryClassCursor.Cursor β) {a b : ℕ} (first : Local p a)
    (next : ∀ x,Local (f x) b) : Local (KalaiBinaryClassCursor.bind p f) (a+b) :=
  BoundedNativeWord.optional p f first (fun _ _ x _=>next x)

theorem index_local (m b : ℕ) : Local (index m b) (b*Nat.clog 2 m) :=
  certified _ (FairKalaiIndex.choose m b) _ (FairKalaiIndex.concrete m b)

theorem label_local (K b : ℕ) : Local (label K b) (labelBudget K b) := by
  unfold labelBudget
  rw [←LiteralRectangleLabel.length_eq]
  have proof := BoundedNativeWord.map _ (index_local (rectangles K).length b)
    (fun z=>z.bind (fun j => (rectangles K)[j]?))
  have eq : label K b=fun w=>(((index (rectangles K).length b w).1.bind (fun j => (rectangles K)[j]?)),
      (index (rectangles K).length b w).2) := by
    funext w
    unfold label
    cases h : index (rectangles K).length b w with
    | mk z rest=>cases z <;> simp [KalaiBinaryClassCursor.bind,h]
  rw [eq]
  exact proof

theorem legal_of_label {K b : ℕ} {w : List Bool} {x : ℕ×ℕ} (seen : (label K b w).1=some x) :
    2*x.1+x.2≤K := by
  rcases x with ⟨i,j⟩
  unfold label at seen
  cases e : index (rectangles K).length b w with
  | mk z rest=>
    cases z with
    | none=>simp [KalaiBinaryClassCursor.bind,e] at seen
    | some k=>
      have get : (rectangles K)[k]?=some (i,j) := by
        simpa only [KalaiBinaryClassCursor.bind,e] using seen
      exact legal.mp (List.mem_of_getElem? get)

private theorem values_injective : Function.Injective FactorList.values := by
  intro x y eq
  cases x
  cases y
  cases eq
  rfl

theorem interval_local (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lo hi blocks steps : ℕ) :
    Local (factored rh grh lo hi blocks steps) ((steps+1)*(blocks*Nat.clog 2 hi)) := by
  let p := factored rh grh lo hi blocks steps
  let erased : FairCursorLaw.Cursor (Option (List ℕ)) := fun w=>FairFactoredInterval.erased (p w)
  have cert : Local erased ((steps+1)*(blocks*Nat.clog 2 hi)) :=
    certified erased (FairFactoredInterval.trial lo hi blocks steps) _
      (FairFactoredInterval.concrete rh grh lo hi blocks steps)
  exact pull (p:=p) (q:=erased) (Option.map FactorList.values) (Option.map_injective values_injective)
    (fun _=>rfl) cert

private theorem selected (d u v : FactorList) (a : ℕ) :
    Local (if a+1≤d.values.prod then KalaiBinaryClassCursor.pureValue (d,u,v,a)
      else KalaiBinaryClassCursor.reject) 0 := by
  by_cases keep : a+1≤d.values.prod
  · simpa only [if_pos keep,KalaiBinaryClassCursor.pureValue,FairCursorLaw.pureValue] using!
      (BoundedNativeWord.pure (some (d,u,v,a)))
  · simpa only [if_neg keep,KalaiBinaryClassCursor.reject,FairCursorLaw.pureValue] using!
      (BoundedNativeWord.pure (none : Option LiteralRectangleFront.Packed))

theorem rectangle_local (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (K i j : ℕ) (L : Limits) (ok : 2*i+j≤K) :
    Local (LiteralRectangleFront.native rh grh K i j L) (rectangleBudget K L) := by
  let B := L.blocks*(K+1)
  let D := L.inner*((L.chain+1)*B)
  have band (s : ℕ) (hs : s≤K) : Nat.clog 2 (bandUpper s)≤K+1 := by
    have small : bandUpper s≤2^(s+1) := Nat.sub_le _ _
    exact ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr small).trans (by omega)
  have middle : Nat.clog 2 (2^(K-2*i-j))≤K+1 := by
    rw [Nat.clog_pow _ _ (by decide : 1<2)]
    omega
  have offset : Local (index (2^(i+1)) L.blocks) B := by
    apply increase (index_local _ _)
    rw [Nat.clog_pow _ _ (by decide : 1<2)]
    exact Nat.mul_le_mul_left _ (by omega)
  have listBudget (lo hi : ℕ) (h : Nat.clog 2 hi≤K+1) :
      Local (KalaiBinaryClassCursor.retry (factored rh grh lo hi L.blocks L.chain) L.inner) D :=
    increase (BoundedNativeWord.retry _ (interval_local rh grh lo hi L.blocks L.chain) L.inner)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))
  have all : Local (LiteralRectangleFront.native rh grh K i j L) (D+(D+(D+(B+0)))) := by
    unfold LiteralRectangleFront.native
    apply bind_local _ _ (listBudget _ _ (band i (by omega)))
    intro d
    apply bind_local _ _ (listBudget _ _ (band j (by omega)))
    intro u
    apply bind_local _ _ (listBudget _ _ middle)
    intro v
    apply bind_local _ _ offset
    exact selected d u v
  convert all using 1
  dsimp [rectangleBudget,D,B]
  ring

theorem «prefix» (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K : ℕ) (L : Limits) :
    Local (LiteralProposalFront.native rh grh K L) (labelBudget K L.blocks+rectangleBudget K L) := by
  unfold LiteralProposalFront.native
  apply BoundedNativeWord.optional _ _ (label_local K L.blocks)
  intro w _ x reached
  exact BoundedNativeWord.map _ (rectangle_local rh grh K x.1 x.2 L (legal_of_label reached))
    (Option.map fun p=>(x,p))

end BoundedRectangleWord

set_option linter.hashCommand false in
#print axioms BoundedRectangleWord.prefix
