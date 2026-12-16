module

public import LPPGeometryTransfer

@[expose] public section

/-! Astra 6.2. The geometric counting step consumes a finite embedding
of Picard classes and a cardinal bound on each marked stabilizer. -/

noncomputable section
namespace BitGenusPlaneOrbit
open LPPActualPicard LPPIntegralAutomorphisms LPPPicardQuintics LPPPrintedFibres LPPWeilBox
open CantorRawQuinticFibre CantorRawQuinticMass
set_option maxHeartbeats 6000000

variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1 < p)] {a b : ℤ}

structure OrbitMass (R : Regular p a b) (z : ℕ) where
  embed : PicStar R ↪ ↥(orbitClasses p z)
  small : ∀ x, stabilizerSize (representative (embed x)) ≤ rootCount p a b

def embeddingOfCard {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α ≤ Nat.card β) : α ↪ β := by
  letI : Fintype α := Fintype.ofFinite _
  letI : Fintype β := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact Classical.choice (Function.Embedding.nonempty_of_card_le h)

private theorem cardAny (α : Type*) (F : Fintype α) :
    Nat.card α = @Fintype.card α F := @Nat.card_eq_fintype_card α F

theorem stabilizerCard (f : Polynomial (ZMod p)) :
    Nat.card (Stabilizer f) = stabilizerSize f := by
  unfold stabilizerSize
  apply cardAny

def fromMass {R : Regular p a b} {z : ℕ} (G : OrbitMass R z) : GeometricRealization R z := by
  let cls := Quotient.mk (pairSetoid R)
  refine ⟨fun I => G.embed (cls I),?_,?_⟩
  · intro I J
    constructor
    · intro same
      exact (actual_isomorphic R I J).mp (G.embed.injective same)
    · intro same
      exact congrArg G.embed ((actual_isomorphic R I J).mpr same)
  · intro I
    letI : Finite (Automorphism I.1) := finiteAutomorphisms R.large R.box R.regular I.1
    let f := representative (G.embed (cls I))
    have target : Nat.card (Automorphism I.1) = rootCount p a b :=
      weight_card R.large R.box R.regular I.1
    have h : stabilizerSize f ≤ Nat.card (Automorphism I.1) := (G.small (cls I)).trans_eq target.symm
    change Stabilizer f ↪ Automorphism I.1
    exact embeddingOfCard ((stabilizerCard f).trans_le h)

def toMass {R : Regular p a b} {z : ℕ} (G : GeometricRealization R z) : OrbitMass R z := by
  let emb := rawEmbedding G
  refine ⟨emb,?_⟩
  intro x
  apply stabilizer_le G

def OrbitMassInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ)
    (R : Regular p a b) (_ : Odd a) (_ : ¬(p:ℤ)∣b) (_ : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (z : ℕ) (_ : (weilPolynomial p a b).eval 1=z), Nonempty (OrbitMass R z)

theorem exact_boundary : OrbitMassInput ↔ GeometricInput := by
  constructor
  · intro H p hp h0 h1 a b row odd ordinary regular z order
    obtain ⟨G⟩ := H p a b row odd ordinary regular z order
    exact ⟨fromMass G⟩
  · intro H p hp h0 h1 a b row odd ordinary regular z order
    obtain ⟨G⟩ := H p a b row odd ordinary regular z order
    exact ⟨toMass G⟩

end BitGenusPlaneOrbit

set_option linter.hashCommand false in
#print axioms BitGenusPlaneOrbit.exact_boundary
