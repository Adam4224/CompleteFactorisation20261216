module

public import BitTapePreHitMainMark
public import BitTapePreHitMainSample
public import BitTapeAutoFieldPhysical

@[expose] public section

/-! Replay the complete sampled packet of a paid call, including the
mark, exact single-field search and four random vectors. -/
noncomputable section
namespace BitTape.PreHit.Main.Exact
open BitYBackend (Call Final)
open BitSparseCoreMounted (run solvePacket field load load_decode)
open SparseSupportTranspose (Table)
open SparseSolverField (width Seed)
open BitSparseLiveReserve (Mounted)
open BitSparseIndexed (tabulate get_tabulate)
open BitSparseCost (front back canonical)
open BitTape.Pick.Live (pattern actual Proper)
open KalaiExactCoin (encode Word readWord value)
open LiteralSparsePacket (write packet)
open SparsePrintedIteration (Pattern)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 80000
variable {k N j : ℕ} {w tail : List Bool} {marks : List (ℕ×ZMod 2)}

open BitTape.Site (keyWidth key_fit)
open BitTape.Pass (weight)
open BitTape.Law (seeds)
open BitTape.Pick.Finish (m n)
open SparseBitField (seedWord)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
variable (x : Call k N)

def widthKey := keyWidth (m x) (n x)
def initial (j : ℕ) := Mark.initial (actual x) (widthKey x) j
def steps (j : ℕ) :=
  Mark.ticks (weight (front (actual x))) (m x) (n x) (widthKey x) j
def finished (i : Fin x.rows) :=
  Pipeline.output (m x) (n x) (widthKey x) (width (m x)) i.val
    (Field.literal (seedWord (first i))) (Trial.matrix (front (actual x)) (widthKey x)) (some x.payload)

theorem exec (hit : Stage.Paid x j tail) :
    ∃ (b : Word j) (i : Fin x.rows) (t : Pick.Finish.packet x),
      x.tail=encode j b ++ write t ++ tail ∧ i.val=value j b ∧
      (canonical (first i) (actual x) i (seeds (first i) (actual x) t)).reply=some x.payload ∧
      Mark.program.Exec (initial x j) (finished x i) (encode j b ++ write t) (steps x j) := by
  obtain ⟨b,i,t,word,mark,reply⟩ := sample x hit
  have h := Mark.exec (actual x) i (key_fit _ _).1 (key_fit _ _).2 b mark t
  have out : Pipeline.after (AutoField.seed i) (actual x) i (seeds (AutoField.seed i) (actual x) t)
      (widthKey x) = finished x i := by
    change Pipeline.after (first i) (actual x) i (seeds (first i) (actual x) t) (widthKey x) = _
    unfold Pipeline.after
    rw [reply]
    rfl
  refine ⟨b,i,t,word,mark,reply,?_⟩
  rw [←out]
  exact h

def machine := Draw.compile Mark.program.rule Mark.program.done

theorem physical (hit : Stage.Paid x j tail) :
    ∃ pre i, x.tail=pre ++ tail ∧
      pre.length=j+(3*m x+n x)*width (m x) ∧
      ∀ p r, Draw.Covers r p pre →
        machine.Halts r
          (enter Mark.program.start (Block.fill Mark.program.Aux (initial x j)) p)
          (enter Mark.program.done (Block.fill Mark.program.Aux (finished x i)) (p+pre.length))
          (2*steps x j) := by
  obtain ⟨b,i,t,word,_,_,h⟩ := exec x hit
  exact ⟨_,i,word,by rw [List.length_append,LiteralSparsePacket.encode_length,Law.write_length];rfl,
    h.paid⟩

theorem cost (late : 15≤k) :
    Rate (2*base k) (fun N (x : Call k N)=>2*steps x x.mark) := by
  have inc := (Call.visits_rate late).mono (g:=fun N (x : Call k N)=>weight (front (actual x)))
    (Filter.Eventually.of_forall fun _ x=>Pick.Live.sparsity x)
  have h := Call.rows_rate late
  have g := Call.columns_rate late
  have b := AutoField.rate inc h g
  have overhead := ((Rate.c 2).left (((((Rate.c 2).left (Call.mark_rate late)).add
    ((Rate.c 2).left (h.add g).size)).add (Rate.c 4)).add (Rate.c 1))).widen b.sign
  refine (overhead.add b).mono (Filter.Eventually.of_forall ?_)
  intro N z
  unfold steps widthKey Mark.ticks Mark.price AutoField.cost
  simp only [Pick.Finish.m,Pick.Finish.n,Fintype.card_fin]
  rw [Nat.mul_add]
  exact le_rfl

end BitTape.PreHit.Main.Exact
#print axioms BitTape.PreHit.Main.Exact.physical
#print axioms BitTape.PreHit.Main.Exact.cost
