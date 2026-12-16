module

public import BoundedClassWord
public import LiteralClassVector

@[expose] public section

/-! Astra 6.2. The uniform law on the explicit fair word. Padding a
sufficient word preserves the restrictions of all R completed class draws.
The horizon is the printed integer per-call budget times R. -/
noncomputable section
namespace BoundedClassVector
open FairCursorLaw FairStoppedSuffix FairStoppedSuffix.Reader BoundedNativeWord
open LiteralClassVector ClassSamplerPrecision KalaiClassLaw KalaiOuterAcceptance
open Filter AdaptiveClassDraw
open scoped Classical BigOperators Topology

theorem locality (p : Cursor (Option α)) {a : ℕ} (h : Local p a) (n : ℕ) :
    Local (sample p n) (n*a) := by
  induction n with
  | zero=>rw [Nat.zero_mul];exact BoundedNativeWord.pure (some (Fin.elim0 : Fin 0→α))
  | succ n ih=>
    simp only [sample,Nat.succ_mul]
    rw [Nat.add_comm (n*a) a]
    apply chain_of_reached _ _ h
    intro w _
    cases (p w).1 with
    | none=>exact increase (BoundedNativeWord.pure none) (Nat.zero_le _)
    | some x=>exact BoundedNativeWord.map _ ih (Option.map (pack n x))

theorem word (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤scale N → ∀r R : ℕ, 2≤r → 1≤R → 2*R*(19+4*scale N)≤2^r →
    let K:=scale N
    let L:=PhysicalRectangleRatio.limits K r (count K r)
    ∀ event : (Fin R→Reduced N)→Bool,∀m,R*BoundedClassWord.horizon K L≤m →
      (1/2:ℝ)*((∑ t : Fin R→Reduced N,score (event t))/(Fintype.card (Fin R→Reduced N):ℝ))≤
      uniform m (fun w=>score (((sample (KalaiBinaryClassCursor.accepted rh grh N L) R w).1).elim false event)) := by
  filter_upwards [LiteralClassVector.bits rh grh] with N previous
  intro odd large r R acc many precision
  dsimp only
  intro event m room
  let K:=scale N
  let L:=PhysicalRectangleRatio.limits K r (count K r)
  let p:=KalaiBinaryClassCursor.accepted rh grh N L
  obtain ⟨B,bound⟩:=previous odd large r R acc many precision event
  have enough:=bound (m+B) (by omega)
  let pay:=fun z : Option (Fin R→Reduced N)=>score (z.elim false event)
  have fixed:=stabilize (sample p R) (locality p (BoundedClassWord.actual rh grh N L) R) pay m room B
  exact enough.trans_eq fixed

def precisionBits (K R : ℕ) := 2+R.size+(19+4*K).size

theorem precisionBits_ok (K R : ℕ) :
    2≤precisionBits K R ∧ 2*R*(19+4*K)≤2^(precisionBits K R) := by
  constructor
  · unfold precisionBits;omega
  · unfold precisionBits
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2≤(2:ℕ)^2) (Nat.lt_size_self R).le)
      (Nat.lt_size_self (19+4*K)).le

end BoundedClassVector
set_option linter.hashCommand false in
#print axioms BoundedClassVector.word
