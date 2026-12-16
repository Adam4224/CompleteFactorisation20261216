module

public import BitTapeLawSeeds

@[expose] public section

/-! Every physical word of the required length has one packet and one
canonical tuple of solver inputs. No averaging or padding of the
field alphabet is used in the transfer. -/
noncomputable section
namespace BitTape.Law
open SparseSolverField (Seed width)
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds events)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed tabulate)
open BitSparseCost (canonical)
open BitTape.Field (poly)
open BitTape.Sparse (rowInput colInput)
open LiteralSparseFair (Raw)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 14000
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : Matrix R C (ZMod 2)} {k : ℕ}

def size (m n k : ℕ) := (3*m+n)*k

theorem write_length {m n : ℕ} (t : Input m n k) :
    (LiteralSparsePacket.write t).length = size m n k := by
  rw [LiteralSparsePacket.write_length,Nat.zero_add]
  rfl

def fair (m n k : ℕ) : Input m n k ≃ Raw (size m n k) :=
  Equiv.ofBijective (fun t => ⟨LiteralSparsePacket.write t,write_length t⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun _ _ h => LiteralSparseFair.injective (congrArg Subtype.val h), by
        have h := Fintype.card_congr (LiteralSparseFair.fair 0 m n k)
        rw [Nat.zero_add] at h
        exact h⟩)

theorem decode_write {m n : ℕ} (t : Raw (size m n k)) :
    LiteralSparsePacket.write ((fair m n k).symm t) = t.val :=
  congrArg Subtype.val ((fair m n k).apply_symm_apply t)

theorem input_card (m n k : ℕ) :
    Fintype.card (Input m n k) = 2^size m n k := by
  rw [Fintype.card_congr (fair m n k),←Fintype.card_congr (LiteralSparseFair.rawEquiv _),
    KalaiExactCoin.word_card]

def rawSeeds (s : Seed k) (P : Pattern A) :
    Raw (size (Fintype.card R) (Fintype.card C) k) ≃ Seeds R C s.Scalar :=
  (fair _ _ _).symm.trans (seeds s P)

theorem count {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    (events (fun x => p (e x))).card = (events p).card := by
  have h : (events (fun x => p (e x))).map e.toEmbedding = events p := by
    ext y
    simp only [Finset.mem_map,SparseFiniteSolver.mem_events,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact h
    · intro hy
      exact ⟨e.symm y,by simpa only [Equiv.apply_symm_apply] using hy,e.apply_symm_apply y⟩
  rw [← h,Finset.card_map]

variable [DecidableEq R] [DecidableEq C]
variable (s : Seed (width (Fintype.card R))) (P : Pattern A) (i : R)
  (feasible : RetainedPivotMarkCore.Feasible A i)

include feasible in
theorem transfer {X : Type} [Fintype X] (e : X ≃ Seeds R C s.Scalar) :
    (16*Fintype.card R) * (events (fun t => (canonical s P i (e t)).reply=none)).card ≤
      Fintype.card X := by
  rw [count e (fun t => (canonical s P i t).reply=none),Fintype.card_congr e]
  exact BitSparseCost.finite_failure s P i feasible

include feasible in
theorem finite_failure :
    (16*Fintype.card R) * (events (fun t => (canonical s P i (seeds s P t)).reply=none)).card ≤
      Fintype.card (Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R))) :=
  transfer s P i feasible (seeds s P)

include feasible in
theorem raw_failure :
    (16*Fintype.card R) * (events (fun t => (canonical s P i (rawSeeds s P t)).reply=none)).card ≤
      2^size (Fintype.card R) (Fintype.card C) (width (Fintype.card R)) := by
  have h := transfer s P i feasible (rawSeeds s P)
  rw [←Fintype.card_congr (LiteralSparseFair.rawEquiv _),KalaiExactCoin.word_card] at h
  exact h

end BitTape.Law
#print axioms BitTape.Law.finite_failure
#print axioms BitTape.Law.raw_failure
