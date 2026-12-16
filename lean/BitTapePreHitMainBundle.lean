module

public import BitTapePreHitMainFit

@[expose] public section

/-! A field-parameter stream carried through the solver and both folds.
The front callback must supply this stream before the packet draw.
Its presence is explicit in both callback obligations. -/
noncomputable section
namespace BitTape.PreHit.Main.Bundle
open BitTape.Compact (bin)
open BitXHeap (Safe encode)
open BitYBackend (Rate Cost Final)
open BitYCutoff (f)
open BitZPrice (index)
open LateAuxiliarySchedule (base)
open BitPublicAttempt (Ready)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)
open Filter
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 200000
variable {k N n : ℕ} {w tail : List Bool}
open Front (Mem Wide bank source Direct)
open BitTape.PreHit.Main.Joined (answer pair rational scalar route returned)


abbrev Slot := Joined.Stack ⊕ Unit
abbrev Data (k : ℕ) := ∀ N,Final k N → List Cell

def frame (v : Joined.Mem) (params : List Cell) : Store Slot Cell
  | .inl i => v i
  | .inr _ => params

variable (B : Draw.Block Wide)
def Enter (k N : ℕ) (w : List Bool) (n : ℕ) (data : Final k N → List Cell) [NeZero N] : Prop :=
  ∃ (z : Final k N) (c : Store Compact.Stack Cell) (u t : List Bool) (d : Factor N),
    B.Exec (source k N) (bank c (Joined.initial z)) u n ∧ c .d=[] ∧
    c .clock=data z ∧ u++z.call.tail <+: w ∧ (z.scalars.map Prod.fst).Pairwise (·<·) ∧
    Stage.Paid z.call z.call.mark t ∧ Stage.Completed z d

def Runs (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : ℕ→ℕ) (data : Data k) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ, ∀ w : List Bool, D≤w.length → ∀ r : Ready k N,∀ d t,
      Main.Win r rh grh w d t → Direct B k N w (s N) ∨ Enter B k N w (s N) (data N)

structure Field (P : Block Slot) (z : Final k N) (field : ℕ) (params : List Cell) : Prop where
  factor : ∀ (i : Fin z.call.rows) (a : ZMod N), rational z=.row a →
    ∀ d : Factor N,route z a=.factor d.val d.property →
    ∃ s extras, P.Exec (frame (returned z i) params) (frame s extras) field ∧ answer s d
  residue : ∀ (i : Fin z.call.rows) (a : ZMod N), rational z=.row a →
    ∀ r v,route z a=.row v → scalar z=some r →
    ∃ s extras, P.Exec (frame (returned z i) params) (frame s extras) field ∧ pair s r v

def Fields (P : Block Slot) (k : ℕ) (q : Cost (Final k)) (data : Data k) : Prop :=
  ∀ᶠ N : ℕ in atTop,∀ z : Final k N, Field P z (q N z) (data N z)

end BitTape.PreHit.Main.Bundle
#print axioms BitTape.PreHit.Main.Bundle.Runs
#print axioms BitTape.PreHit.Main.Bundle.Fields
