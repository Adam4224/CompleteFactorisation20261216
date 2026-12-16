module

public import BitTapePackRegisters
public import BitTapePackContracts

@[expose] public section

/-! This link exports exactly the occupied matrix, archive, scalar and
denominator ports required by the physical mark-and-solve controller. -/
namespace BitTape.Packing
open BitXCode (T num)
open TreeIO (tape width)
open BitYBackend (Final Rate Cost)
open Order.Lift (Slot Mem put cp cp_run mv mv_run erase)
open Once (Port bank)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 590000
set_option synthInstance.maxSize 56000
noncomputable section

open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open BitSparseCost (front)
open Pick.Live (actual)
open BitTape.Compact (bin)
open Survey (main aux m₀ largest state target priv piv)
open Header (args info allowance)
variable {k N M : ℕ} {z : Final k N} {ctx : T}
namespace Build



def link : Link Slot Wide where
  toSlot i := match i.val with
    | 0 => some (.inl .kept)
    | 1 => some (.inl .pivots)
    | 2 => some (.inl .scalars)
    | 3 => some (.inl .start)
    | 4 => some (.inl .ctx)
    | 5 => some (.inl .k)
    | 6 => some (.inl .n)
    | 7 => some (.inl .denoms)
    | 8 => some (.inl .raw)
    | 9 => some (.inl .mark)
    | 11 => some (.inr (.inl (.inl (.inl (.inl (.inr .edge))))))
    | 14 => some (.inr (.inl (.inl (.inl (.inr .n)))))
    | 15 => some (.inr (.inl (.inl (.inl (.inr .w)))))
    | 16 => some (.inr (.inl (.inl (.inl (.inr .key)))))
    | 17 => some (.inr (.inl (.inl (.inl (.inr .index)))))
    | 19 => some (.inr (.inl (.inl (.inr .key))))
    | 20 => some (.inr (.inr .width))
    | 21 => some (.inr (.inl (.inr .base)))
    | 22 => some (.inr (.inl (.inr .modulus)))
    | 24 => some (.inr (.inl (.inl (.inr .data))))
    | 25 => some (.inr (.inl (.inl (.inr .log))))
    | 26 => some (.inr (.inr .denoms))
    | _ => none
  fromSlot
    | .inl .kept => some 0
    | .inl .pivots => some 1
    | .inl .scalars => some 2
    | .inl .start => some 3
    | .inl .ctx => some 4
    | .inl .k => some 5
    | .inl .n => some 6
    | .inl .denoms => some 7
    | .inl .raw => some 8
    | .inl .mark => some 9
    | .inr (.inl (.inl (.inl (.inl (.inr .edge))))) => some 11
    | .inr (.inl (.inl (.inl (.inr .n)))) => some 14
    | .inr (.inl (.inl (.inl (.inr .w)))) => some 15
    | .inr (.inl (.inl (.inl (.inr .key)))) => some 16
    | .inr (.inl (.inl (.inl (.inr .index)))) => some 17
    | .inr (.inl (.inl (.inr .key))) => some 19
    | .inr (.inr .width) => some 20
    | .inr (.inl (.inr .base)) => some 21
    | .inr (.inl (.inr .modulus)) => some 22
    | .inr (.inl (.inl (.inr .data))) => some 24
    | .inr (.inl (.inl (.inr .log))) => some 25
    | .inr (.inr .denoms) => some 26
    | _ => none
  forward := by intro i j h;fin_cases i <;> cases h <;> rfl
  backward := by
    rintro (i|(((((j|i)|i)|i)|i)|i)) n h
    all_goals first | contradiction | (cases i <;> cases h <;> rfl)

theorem exact_initial (z : Final k N) :
    PreHit.Main.Exact.initial z.call z.call.mark =
      PreHit.Main.Mark.raw z.call.rows z.call.chart.1 (Chart.w z) z.call.mark
        (Trial.matrix (front (actual z.call)) (Chart.w z)) := by
  simp only [PreHit.Main.Exact.initial,PreHit.Main.Mark.initial,PreHit.Main.Exact.widthKey,Pick.Finish.m,Pick.Finish.n,
    Site.keyWidth,Fintype.card_fin,Chart.w]
  rfl

def exposed (z : Final k N) (m n w j : ℕ) (v : L) : Mem := fun i=>match i.val with
  | 11 => v
  | 14 => Trim.tally n
  | 15 => Trim.tally w
  | 16 => bin m
  | 17 => Trim.tally j
  | 19 => Tickets.template (Archive.W z)
  | 20 => Rational.Build.zeros (Rational.Build.Live.width z.call)
  | 21 => Pick.Scalar.num N.size (z.start%N)
  | 22 => Pick.Scalar.num N.size N
  | 24 => Pick.source (Archive.W z) z.call.archive (Pick.Content.body z.call.archive)
  | 25 => Chrono.Scalar.table (Archive.W z) z.scalars
  | 26 => Rational.Build.Prepare.source z.call.F
  | _ => []



def assembled (z : Final k N) (m n w j : ℕ) (v : L) : Store Wide Cell :=
  Sum.elim (fun _=>[]) (Rational.Trial.bank z.call
    (Pick.Finish.bank (Pick.Join.mount z.call.archive (Pick.Content.body z.call.archive) z.scalars
      (PreHit.Main.Mark.raw m n w j v)) N z.start []) [] [] [])

theorem routing (z : Final k N) (m n w j : ℕ) (v : L) :
    ∀ i, exposed z m n w j v i=link.get (assembled z m n w j v) i := by
  intro i;fin_cases i <;> rfl

theorem clear (z : Final k N) (m n w j : ℕ) (v : L) :
    ∀ i,link.fromSlot i=none → Packing.initial z ctx i=assembled z m n w j v i := by
  rintro (i|(((((a|i)|i)|i)|i)|i)) e
  all_goals first | (cases i <;> first | contradiction | rfl) | (cases a <;> rfl)

theorem assembled_eq (z : Final k N) : Packing.output z =
    assembled z z.call.rows z.call.chart.1 (Chart.w z) z.call.mark
      (Trial.matrix (front (actual z.call)) (Chart.w z)) := by
  simp only [Packing.output,PreHit.Main.Joined.initial,exact_initial,assembled]

theorem connect {P : Block Slot} {n : ℕ}
    (h : P.Exec (initial z ctx) (deliver z) n) :
    (link.subcall P).Exec (Packing.initial z ctx) (Packing.output z) n := by
  apply link.subrun h
  · intro i;fin_cases i <;> rfl
  · rw [assembled_eq]
    exact routing z z.call.rows z.call.chart.1 (Chart.w z) z.call.mark
      (Trial.matrix (front (actual z.call)) (Chart.w z))
  · rw [assembled_eq]
    exact clear z z.call.rows z.call.chart.1 (Chart.w z) z.call.mark
      (Trial.matrix (front (actual z.call)) (Chart.w z))

end Build
end
end BitTape.Packing
#print axioms BitTape.Packing.Build.connect
