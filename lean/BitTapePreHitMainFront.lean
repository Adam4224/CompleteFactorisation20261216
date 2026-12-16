module

public import BitTapePreHitMainEnding
public import BitTapePreHitMainBudget
public import BitTapePrePad
public import BitTapeChoice
public import BitYDispatchRate

@[expose] public section

/-! Interface between the setup / probe / capture part of a main
attempt and the sampled solver with physical reconstruction. -/
noncomputable section
namespace BitTape.PreHit.Main.Front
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

abbrev Wide := Compact.Stack ⊕ Joined.Stack
abbrev Mem := Store Wide Cell

def bank (c : Store Compact.Stack Cell) (v : Joined.Mem) : Mem
  | .inl i => c i
  | .inr i => v i
def source (k N : ℕ) := bank (Compact.source N (index k N) (f k N)) (fun _=>[])

variable (B : Draw.Block Wide)
def Direct (k N : ℕ) (w : List Bool) (n : ℕ) : Prop :=
  ∃ (v : Mem) (u : List Bool) (d : ℕ), B.Exec (source k N) v u n ∧ u <+: w ∧ Safe N d ∧
    v (.inl .x)=bin N ∧ v (.inl .d)=bin d

def Enter (k N : ℕ) (w : List Bool) (n : ℕ) [NeZero N] : Prop :=
  ∃ (z : Final k N) (c : Store Compact.Stack Cell) (u tail : List Bool) (d : Factor N),
    B.Exec (source k N) (bank c (Joined.initial z)) u n ∧ c .d=[] ∧
    u++z.call.tail <+: w ∧ (z.scalars.map Prod.fst).Pairwise (·<·) ∧
    Stage.Paid z.call z.call.mark tail ∧ Stage.Completed z d

def Runs (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : ℕ→ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ, ∀ w : List Bool, D≤w.length → ∀ r : Ready k N,∀ d t,
      Main.Win r rh grh w d t → Direct B k N w (s N) ∨ Enter B k N w (s N)

def Fields (P : Block Joined.Stack) (k : ℕ) (q : Cost (Final k)) : Prop :=
  ∀ᶠ N : ℕ in atTop,∀ z : Final k N, Joined.Fields P z (q N z)

end BitTape.PreHit.Main.Front
#print axioms BitTape.PreHit.Main.Front.Runs
