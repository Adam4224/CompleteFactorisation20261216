module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.NormNum

/-! # Complete integer factorisation

Theorem 1.1, including the bounds over all inputs and over composites.
The only sources of randomness are the fresh bits requested by the finite
transition table. Time counts physical transitions through the first halt.
The input and output have separate heads and all work tapes start blank.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace BitTape
open Turing
variable {I Γ Q : Type}

/-- Symbols used for binary data and internal delimiters. The blank is none. -/
inductive Cell where
  | bit (b : Bool)
  | mark
  | sep
  | last

/-- A binary word represented as nonblank cells. -/
def bits (bs : List Bool) := bs.map Cell.bit

/-- A snapshot of just the scanned symbols. -/
abbrev View (I Γ : Type) := I → Option Γ

/-- Each tape gets one stationary, movement or writing instruction per tick. -/
inductive Motion (Γ : Type) where
  | stay
  | left
  | right
  | write (c : Option Γ)

/-- One two-way tape for each index. -/
abbrev Surface (I Γ : Type) := I → Tape (Option Γ)
/-- The random tape is read in increasing order. -/
abbrev Stream := ℕ → Bool

/-- Execute one instruction on one tape. -/
def Motion.act : Motion Γ → Tape (Option Γ) → Tape (Option Γ)
  | .stay, t => t
  | .left, t => t.move .left
  | .right, t => t.move .right
  | .write c, t => t.write c

/-- The external cursor counts consumed bits. The table cannot inspect it. -/
structure State (I Γ Q : Type) where
  control : Q
  tapes : Surface I Γ
  cursor : ℕ

/-- Control and head symbols determine whether to request a bit. -/
structure Machine (I Γ Q : Type) where
  stop : Q → Bool
  ask : Q → View I Γ → Bool
  table : Q → View I Γ → Bool → Q × (I → Motion Γ)

/-- Read the heads without access to the rest of the tapes. -/
def heads (s : Surface I Γ) : View I Γ := fun i => (s i).head

/-- One physical step. A halted state is absorbing. -/
def Machine.next (M : Machine I Γ Q) (w : Stream) (s : State I Γ Q) : State I Γ Q :=
  if M.stop s.control then s else
  let v := heads s.tapes
  let a := M.ask s.control v
  let z := M.table s.control v (if a then w s.cursor else false)
  ⟨z.1, fun i => (z.2 i).act (s.tapes i), s.cursor + a.toNat⟩

/-- Place a finite word at the head with blanks elsewhere. -/
def load (xs : List Γ) : Tape (Option Γ) := Tape.mk₁ (xs.map some)

end BitTape

namespace BitXHeap
/-- Finite sequences of bits. -/
abbrev Word := List Bool

/-- Low-bit-first interpretation. -/
def value : Word → ℕ
  | [] => 0
  | b :: bs => 2 * value bs + b.toNat

/-- Write exactly the indicated number of digits, low bit first. -/
def encode : ℕ → ℕ → Word
  | 0, _ => []
  | w+1, n => decide (n % 2 = 1) :: encode w (n/2)
end BitXHeap

open BitXHeap
namespace BitYBatch
-- Keep this definition's list matcher separate from BitXHeap.value's.
-- In Solution the two definitions are compiled in separate modules.
set_option bootstrap.genMatcherCode false in
/-- A one marks each following data bit. -/
def tagged : Word → Word
  | [] => []
  | b :: bs => true :: b :: tagged bs
end BitYBatch

namespace BitZOutput
open BitYBatch (tagged)
/-- Zero in tag position ends one factor. -/
def emit (p : ℕ) : Word := tagged (encode p.size p) ++ [false]

/-- Concatenate the codes of all factors, retaining multiplicity. -/
def write : List ℕ → Word
  | [] => []
  | p::ps => emit p ++ write ps

/-- Accumulate a word in reverse and read it at the delimiter. -/
def parse (acc : Word) : Word → Option (List ℕ)
  | [] => if acc.isEmpty then some [] else none
  | [true] => none
  | false::bs => (parse [] bs).map (value acc.reverse :: ·)
  | true::b::bs => parse (b::acc) bs

/-- Decode the entire output starting with an empty accumulator. -/
def decode (w : Word) := parse [] w
end BitZOutput

noncomputable section
namespace BitZFair
/-- Countably many coin outcomes. -/
abbrev Bits := ℕ → Bool
/-- One fair bit. -/
def coin : Measure Bool := bernoulliMeasure false true ⟨1/2, by constructor <;> norm_num⟩
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
/-- The product law of independent fair bits. -/
def law : Measure Bits := Measure.infinitePi (fun _ : ℕ => coin)
end BitZFair

namespace PaperTheorem
/-- Critical-strip zero location for primitive nonprincipal characters. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
    χ.IsPrimitive → χ ≠ 1 → 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / (2 : ℕ)

/-- The logarithmic scale in the subexponential bound. -/
def scale (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ (1/3 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ ((2 : ℕ)/3 : ℝ)

/-- Composite numbers tending to infinity. -/
def compositeAtTop : Filter ℕ :=
  atTop ⊓ Filter.principal {N : ℕ | 1 < N ∧ ¬Nat.Prime N}
end PaperTheorem

open BitTape PaperTheorem MeasureTheory Filter
open scoped ENNReal
namespace OneNorm

variable {A Q : Type}

/-- Input and output are the two Boolean ports. The other indices are work tapes. -/
def initial (q : Q) (N : ℕ) : State (Bool ⊕ A) Cell Q :=
  ⟨q, fun i => match i with
    | .inl false => load (bits (BitXHeap.encode N.size N))
    | .inl true => load []
    | .inr _ => load [], 0⟩

/-- The first halt occurs exactly at transition count t. -/
def first (M : Machine (Bool ⊕ A) Cell Q) (q : Q) (N : ℕ) (w : Stream) (t : ℕ) : Prop :=
  M.stop ((M.next w)^[t] (initial q N)).control = true ∧
    ∀ u < t, M.stop ((M.next w)^[u] (initial q N)).control = false

/-- The input is restored, the output decodes to the complete list of prime
factors and the work tapes are blank. No ordering of the list is required. -/
def answer (N : ℕ) (y : State (Bool ⊕ A) Cell Q) : Prop :=
  ∃ ps : List ℕ, ps.prod = N ∧ (∀ q ∈ ps, Nat.Prime q) ∧
    y.tapes (.inl false) = load (bits (BitXHeap.encode N.size N)) ∧
    y.tapes (.inl true) = load (bits (BitZOutput.write ps)) ∧
    (∀ a, y.tapes (.inr a) = load []) ∧
    BitZOutput.decode (BitZOutput.write ps) = some ps

/-- One finite machine works for every binary integer above one. Every halt
is correct and each fixed input halts almost surely. The two time clauses
determine elapsed time on every stream, including infinite runs. The same
machine attains the all-input, eventual and composite-input upper bounds. -/
theorem completeFactorisation :
    ∃ (A Q : Type) (q : Q) (M : Machine (Bool ⊕ A) Cell Q) (T : ℕ → Stream → ℝ≥0∞),
    RiemannHypothesis → PrimitiveDirichletGRH →
    let mean := fun N => ∫ w, (T N w).toReal ∂BitZFair.law
    let ratio := fun N => Real.log (max 1 (mean N)) / scale N
    let C := (64/9 : ℝ) ^ (1/3 : ℝ)
    Finite (Bool ⊕ A) ∧ Finite (Option Cell) ∧ Finite Q ∧
    (∀ N : ℕ, 1 < N →
      Measurable (T N) ∧
      (∫⁻ w, T N w ∂BitZFair.law) < ∞ ∧
      Integrable (fun w => (T N w).toReal) BitZFair.law ∧
      1 ≤ mean N ∧
      (∀ w t, first M q N w t → T N w = t ∧
        answer N ((M.next w)^[t] (initial q N))) ∧
      (∀ w, (¬ ∃ t, first M q N w t) → T N w = ∞) ∧
      (∀ᵐ w ∂BitZFair.law, ∃ t, first M q N w t ∧
        answer N ((M.next w)^[t] (initial q N)))) ∧
    limsup ratio atTop ≤ C ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, mean N ≤ Real.exp ((C + ε) * scale N)) ∧
    compositeAtTop.NeBot ∧ limsup ratio compositeAtTop ≤ C := by
  sorry

end OneNorm
