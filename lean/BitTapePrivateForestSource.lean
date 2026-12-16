module

public import BitTapePrivateForestData
public import BitScreenArithmeticGate

@[expose] public section

/-! The source walk shared by the genus and elliptic traversals. -/
namespace BitTape.Private.Forest
open SmallFactorDispatcher (Outcome leaf)
open SmallFactorStreamedTrials (Input ret thenRead)

abbrev Node := (a : ℕ) → 0<a → Input (Outcome a)

def walk (next : Node) (skip : Bool) : (h a : ℕ) → 0<a → Input (SmallPart.Tree a)
  | 0,a,s => ret (leaf a s)
  | h+1,a,s =>
    if skip ∧ a=1 then ret (leaf a s)
    else thenRead (next a s) (SmallFactorStreamedWalk.afterInput (walk next skip h))

theorem genus_walk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a : ℕ) (pos : 0<a) :
    walk (fun a p=>SmallFactorStreamedWalk.node rh grh a y L p) true h a pos =
      SmallFactorStreamedWalk.execute rh grh y L h a pos := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    rw [walk,SmallFactorStreamedWalk.execute]
    simp only [true_and]
    split
    · rename_i eq
      subst a
      simp only [dite_true,leaf]
    · exact congrArg (thenRead _) (congrArg SmallFactorStreamedWalk.afterInput (funext fun b=>funext (ih b)))

theorem elliptic_walk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (test : ℕ→Bool)
    (B y L h a : ℕ) (pos : 0<a) :
    walk (BitScreenArithmeticCursor.nodeInput rh grh test B y L) false h a pos =
      BitScreenArithmeticGate.walkInput rh grh test B y L h a pos := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    simp only [walk,BitScreenArithmeticGate.walkInput,Bool.false_eq_true,false_and,ite_false]
    exact congrArg (thenRead _) (congrArg SmallFactorStreamedWalk.afterInput (funext fun b=>funext (ih b)))

theorem then_some {α β : Type} {p : Input α} {q : α→Input β} {w t : List Bool} {x : β}
    (h : thenRead p q w=some (x,t)) : ∃ a u, p w=some (a,u) ∧ q a u=some (x,t) := by
  unfold thenRead at h
  cases e : p w with
  | none => simp [e] at h
  | some y => cases y with
    | mk a u => exact ⟨a,u,rfl,by simpa [e] using h⟩

theorem map_some {α β : Type} {p : Input α} {f : α→β} {w t : List Bool} {x : β}
    (h : SmallFactorStreamedTrials.transform p f w=some (x,t)) : ∃ a, p w=some (a,t) ∧ x=f a := by
  obtain ⟨a,u,he,ha⟩ := then_some h
  have e : (f a,u)=(x,t) := Option.some.inj ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨a,he,rfl⟩

end BitTape.Private.Forest
