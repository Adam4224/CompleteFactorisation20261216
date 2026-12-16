module

public import BitTapeRationalTrial

@[expose] public section

/-! One finite control, one sample and an outcome on every stream.
In particular the solver status, private lookup status, and rational
reconstruction status occupy separate ports. -/
noncomputable section
namespace BitTape.Rational.Trial
open BitYBackend (Call Final Rate)
open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open _root_.Filter
open BitTape.Pick
open BitTape.Pick.Live (actual)
open BitTape.Pick.Finish (m n packet sample)
open SparseSolverField (Seed width)
open BitTape.Law (seeds)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 200000
variable {k N : ℕ}
variable (x : Call k N) (s : Seed (width (Fintype.card (Fin x.rows)))) (i : Fin x.rows)
variable (xs : Stage.Log N)

def fromInput (start p : ℕ) :=
  enter program.start (Block.fill program.Aux (initial x s i xs start)) p

def stoppedState (clock start p : ℕ) (r : Stream) :=
  enter program.done (Block.fill program.Aux (result x s i xs clock start
    (Pipeline.sample s (actual x) p r))) (p+Law.size (m x) (n x) (width (m x)))

def statusPort : Stack ⊕ program.Aux := .inl (.inl (.inl (.inl (.inl (.inr .status)))))
def port (j : Join.Extra) : Stack ⊕ program.Aux := .inl (.inl (.inl (.inr j)))
def residuePort : Stack ⊕ program.Aux := .inl (.inl (.inr .product))

def ratPort (j : Extra) : Stack ⊕ program.Aux := .inl (.inr j)

theorem finite : Finite (Stack ⊕ program.Aux) ∧ Finite (Control (Stack ⊕ program.Aux) Cell program.PC) :=
  program.finite

variable (big : 1<N) (good : Build.Live.Ready x) (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N)
include big good order fit

theorem halts (clock start p : ℕ) (r : Stream) :
    machine.Halts r (fromInput x s i xs start p) (stoppedState x s i xs clock start p r)
      (time x xs) := by
  let v := Packet.sample 0 (m x) (n x) (width (m x)) r p
  have h := (run x s i xs big good clock start v order fit).paid p r
    ((Packet.covers_write r p v).mpr rfl)
  rw [Law.write_length,price_eq] at h
  exact h


theorem physical (clock start p : ℕ) (r : Stream) :
    let v := stoppedState x s i xs clock start p r
    let ans := (BitSparseCost.canonical s (actual x) i (Pipeline.sample s (actual x) p r)).reply
    let privateResult := Finish.finish x xs clock start ans
    let y := out x clock ans
    machine.Halts r (fromInput x s i xs start p) v (time x xs) ∧
      v.cursor = p+(3*x.rows+x.chart.1)*width x.rows ∧
      (v.tapes statusPort).head = some (.bit ans.isSome) ∧
      v.tapes (port .rows) = load (Build.Live.words x (selected x.archive ans)) ∧
      v.tapes (port .ok) = load (Fold.validity privateResult) ∧
      v.tapes residuePort = load (Scalar.num N.size (privateResult.getD 1).val) ∧
      v.tapes (ratPort .acc) = load (Rational.result y .acc) ∧
      v.tapes (ratPort .fail) = load (Rational.result y .fail) ∧
      v.tapes (ratPort .factor) = load (Rational.result y .factor) ∧
      v.tapes (port .log) = load (Chrono.Scalar.table (Stage.width x.archive) xs) ∧
      v.tapes (port .data) = load (Pick.source (Stage.width x.archive) x.archive (Content.body x.archive)) := by
  intro v ans privateResult y
  have h := halts x s i xs big good order fit clock start p r
  obtain ⟨_,cursor,status,rows,ok,pv,log,data⟩ :=
    Finish.physical x s i xs big order fit clock start p r
  exact ⟨h,cursor,status,rows,ok,pv,rfl,rfl,rfl,log,data⟩

end BitTape.Rational.Trial
#print axioms BitTape.Rational.Trial.finite
#print axioms BitTape.Rational.Trial.physical
