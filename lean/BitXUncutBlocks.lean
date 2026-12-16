module

public import BitXUncutStable
public import BoundedClassWord

@[expose] public section

/-! Stability for the native class sampler. The safety margin is a bound on
one binary block. In particular it does not accumulate across retries. -/
namespace BitXUncut.Blocks
open FairCursorLaw (Cursor chain pureValue)
open KalaiBinaryClassCursor (index)
open KalaiFactoredBits (readIndex)
open KalaiExactCoin (readWord)

set_option autoImplicit false
variable {α β : Type*} {B : ℕ}

def Safe (B : ℕ) (p : Cursor α) := Stable B (fun w => some (p w))

theorem pure (B : ℕ) (a : α) : Safe B (pureValue a) := stable_done B a

theorem seq {p : Cursor α} {q : α → Cursor β} (h : Safe B p)
    (k : ∀ w, Safe B (q (p w).1)) : Safe B (chain p q) := by
  refine Stable.bind_reached (p:=fun w => some (p w)) (q:=fun a w => some (q a w)) h ?_
  rintro a ⟨w,t,e⟩
  have seen : p w=(a,t) := Option.some.inj e
  simpa only [seen,Safe] using k w

theorem map {p : Cursor α} (h : Safe B p) (f : α→β) :
    Safe B (fun w=>(f (p w).1,(p w).2)) :=
  seq (q:=fun a=>pureValue (f a)) h (fun _=>pure B _)

theorem pull {p : Cursor α} (f : α→β) (inj : Function.Injective f)
    (h : Safe B (fun w=>(f (p w).1,(p w).2))) : Safe B p := by
  intro w a t e
  have seen : p w=(a,t) := Option.some.inj e
  obtain ⟨u,split,replay⟩ := h w (f a) t (by simp only [seen])
  refine ⟨u,split,fun enough x hx=>?_⟩
  have eq := Prod.mk.inj (Option.some.inj (replay enough x hx))
  exact congrArg some (Prod.ext (inj eq.1) eq.2)

theorem optional {p : Cursor (Option α)} {f : α→Cursor (Option β)}
    (first : Safe B p) (next : ∀w x,(p w).1=some x→Safe B (f x)) :
    Safe B (KalaiBinaryClassCursor.bind p f) := by
  let k : Option α→Cursor (Option β):=fun z=>z.elim (pureValue none) f
  have eq : KalaiBinaryClassCursor.bind p f=chain p k := by
    funext w
    cases e : p w with
    | mk z t => cases z <;> simp [chain,k,KalaiBinaryClassCursor.bind,e,pureValue]
  rw [eq]
  apply seq first
  intro w
  cases e : (p w).1 with
  | none => exact pure _ _
  | some x => exact next w x e

theorem retry {p : Cursor (Option α)} (h : Safe B p) (n : ℕ) :
    Safe B (KalaiBinaryClassCursor.retry p n) := by
  induction n with
  | zero => exact pure _ none
  | succ n ih =>
    let f : Option α→Cursor (Option α) := fun z=>match z with
      | none=>KalaiBinaryClassCursor.retry p n
      | some x=>pureValue (some x)
    have eq : KalaiBinaryClassCursor.retry p (n+1)=chain p f := by
      funext w
      cases e : p w with
      | mk z t => cases z <;> simp [KalaiBinaryClassCursor.retry,chain,f,e,pureValue]
    rw [eq]
    apply seq h
    intro w
    cases (p w).1 with
    | none => exact ih
    | some x => exact pure _ _

/-- On an incomplete block the original cursor returns its entire input.
It has fewer than B bits, so this branch never certifies a stop. -/
def block (k : ℕ) : Cursor (Option (KalaiExactCoin.Word k)) := fun w =>
  match readWord k w with
  | none => (none,w)
  | some (v,t) => (some v,t)

theorem block_safe {k : ℕ} (small : k≤B) : Safe B (block k) := by
  intro w a t e
  change some (block k w) = some (a,t) at e
  unfold block at e
  cases seen : readWord k w with
  | none =>
    rw [seen] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨[],rfl,fun enough => ?_⟩
    obtain ⟨_,_,hit⟩ := FairKalaiIndex.enough_word w (small.trans enough)
    rw [seen] at hit
    contradiction
  | some pair =>
    obtain ⟨v,tail⟩ := pair
    rw [seen] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [←FairKalaiIndex.word_read] at seen
    obtain ⟨u,split,replay⟩ := stable_read B _ w v tail seen
    refine ⟨u,split,fun enough x hx=>?_⟩
    simp only [block,←FairKalaiIndex.word_read,replay enough x hx]

theorem index_safe (m b : ℕ) (small : Nat.clog 2 m≤B) : Safe B (index m b) := by
  induction b with
  | zero => exact pure _ none
  | succ n ih =>
    let k := Nat.clog 2 m
    let next : Option (KalaiExactCoin.Word k)→Cursor (Option ℕ) := fun word =>
      match word with
      | none => pureValue none
      | some v =>
        let j := KalaiExactCoin.value k v
        if j<m then pureValue (some j) else index m n
    have eq : index m (n+1)=chain (block k) next := by
      funext w
      simp only [index,readIndex,chain,block,k]
      cases readWord (Nat.clog 2 m) w with
      | none => rfl
      | some pair =>
        obtain ⟨v,t⟩ := pair
        by_cases good : KalaiExactCoin.value k v<m
        · simp only [next,show KalaiExactCoin.value (Nat.clog 2 m) v<m from good,ite_eq_left good]; rfl
        · simp only [next,ite_eq_right (show ¬KalaiExactCoin.value (Nat.clog 2 m) v<m from good),ite_eq_right good]; rfl
    rw [eq]
    apply seq (block_safe small)
    intro w
    cases (block k w).1 with
    | none => exact pure _ none
    | some v =>
      dsimp only [next]
      split
      · exact pure _ _
      · exact ih

end BitXUncut.Blocks
set_option linter.hashCommand false in
#print axioms BitXUncut.Blocks.index_safe
