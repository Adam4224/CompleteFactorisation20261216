module

public import BitTapePreHitMainJoined

@[expose] public section

/-! All output tapes are determined by the actual accepted answer.
The sample is needed only to prove the execution. -/
noncomputable section
namespace BitTape.PreHit.Main.Joined
open BitYBackend (Call Final Rate)
open BitTape.Pick
open BitTape.Pick.Finish (m n)
open BitTape.Pick.Live (actual)
open BitTape.Rational
open BitTape.Law (seeds)
open SparseSolverField (width)
open LateAuxiliarySchedule (base)
open BitSparseCost (front canonical)
open Exact (first widthKey)
open KalaiExactCoin (Word value encode)
open LiteralSparsePacket (write)
open Filter
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 200000
variable {k N j : ℕ} {tail : List Bool}

variable (z : Final k N)

def account (i : Fin z.call.rows) (ans : Answer) :=
  let x := z.call
  let paid := Pipeline.output (m x) (n x) (widthKey x) (width (m x)) i.val
    (Field.literal (SparseBitField.seedWord (Exact.first i))) (BitTape.Trial.matrix (front (actual x)) (widthKey x)) ans
  let o := (BitPublicFinalClock.selectRun 0 (ids x.archive ans) z.scalars).1
  let joined := Join.bank (Join.purged paid)
    (Pick.source (Pick.Stage.width x.archive) x.archive (Content.body x.archive))
    (bodies (Content.body x.archive) (selected x.archive ans)) []
    (Chrono.Scalar.table (Pick.Stage.width x.archive) z.scalars)
    (Pick.Stage.scalarWords o) (Pick.Stage.success o)
  let p := Finish.finish x z.scalars 0 z.start ans
  let done := Finish.bank (Finish.clear joined) N z.start (Scalar.num N.size (p.getD 1).val)
  let y := Rational.Trial.out x 0 ans
  Rational.Trial.bank x done
    (Rational.result y .acc) (Rational.result y .fail) (Rational.result y .factor)

def returned (i : Fin z.call.rows) := account z i (some z.call.payload)
def scalar := Finish.finish z.call z.scalars 0 z.start (some z.call.payload)
def rational := Build.Live.outcome z.call z.call.ids 0

set_option maxHeartbeats 1050000 in
theorem layout (big : 1<N) (i : Fin z.call.rows) :
    let v := returned z i
    v (.inl (.inl (.inr .rows))) = Build.Live.words z.call z.call.ids ∧
    v (.inl (.inl (.inr .ok))) = Fold.validity (scalar z) ∧
    v (.inl (.inr .product)) = Scalar.num N.size ((scalar z).getD 1).val ∧
    v (.inl (.inr .modulus)) = Scalar.num N.size N ∧
    v (.inr .acc) = Rational.result (rational z) .acc ∧
    v (.inr .fail) = Rational.result (rational z) .fail ∧
    v (.inr .factor) = Rational.result (rational z) .factor := by
  intro v
  simp only [v,returned,account,scalar,rational,Build.Live.words,Rational.Trial.out,
    Rational.Trial.bank,Finish.bank,Finish.clear,Join.bank]
  exact ⟨rfl,(Fold.selected big 0 z.start (ids z.call.archive (some z.call.payload)) z.scalars).1,
    trivial,trivial,rfl,rfl,rfl⟩

theorem paid (big : 1<N) (good : Build.Live.Ready z.call)
    (ord : (z.scalars.map Prod.fst).Pairwise (·<·))
    (hit : Main.Stage.Paid z.call z.call.mark tail) :
    ∃ (v : List Bool) (i : Fin z.call.rows), z.call.tail=v++tail ∧
      v.length=z.call.mark+(3*z.call.rows+z.call.chart.1)*width z.call.rows ∧
      program.Exec (initial z) (returned z i) v (steps z) := by
  obtain ⟨b,i,t,word,_,reply,h⟩ := exec z big good ord hit
  refine ⟨_,i,word,?_,?_⟩
  · rw [List.length_append,LiteralSparsePacket.encode_length,Law.write_length]
    simp only [Law.size,Finish.m,Finish.n,Fintype.card_fin]
  · unfold returned
    rw [← reply]
    exact h

def time := 2*steps z
def machine := Draw.compile program.rule program.done

theorem physical (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀ (z : Final k N),
    (z.scalars.map Prod.fst).Pairwise (·<·) →
    ∀ tail, Main.Stage.Paid z.call z.call.mark tail →
    ∃ v i, z.call.tail=v++tail ∧
      v.length=z.call.mark+(3*z.call.rows+z.call.chart.1)*width z.call.rows ∧
      ∀ p r, Draw.Covers r p v → machine.Halts r
        (enter program.start (Block.fill program.Aux (initial z)) p)
        (enter program.done (Block.fill program.Aux (returned z i)) (p+v.length)) (time z) := by
  filter_upwards [Build.Live.eventual late,eventually_gt_atTop 1] with N good big
  intro z ord t h
  obtain ⟨v,i,word,len,g⟩ := paid z big (good z.call) ord h
  exact ⟨v,i,word,len,g.paid⟩

theorem rate (late : 15≤k) :
    Rate (2*base k) (fun N (z : Final k N)=>time z) := by
  have p := (Rate.c 2).left (Call.mark_rate late)
  have w := (Rate.c 2).left ((Call.rows_rate late).add (Call.columns_rate late)).size
  have a := FieldSearch.rate (Call.rows_rate late)
  have h := ((((p.add w).add (Rate.c 4)).add (Rate.c 1)).widen a.sign).add a
  have c := (Rate.c 2).left ((h.add ((Rate.c 1).widen h.sign)).pull
    (fun N (z : Final k N)=>z.call))
  refine (c.add (Rational.Trial.final_rate late)).mono (Eventually.of_forall ?_)
  intro N v
  unfold time steps
  rw [Nat.mul_add,Rational.Trial.price_eq]
  simp only [pre,widthKey,Finish.m,Finish.n,Fintype.card_fin]
  exact le_rfl

end BitTape.PreHit.Main.Joined
#print axioms BitTape.PreHit.Main.Joined.layout
#print axioms BitTape.PreHit.Main.Joined.physical
#print axioms BitTape.PreHit.Main.Joined.rate
