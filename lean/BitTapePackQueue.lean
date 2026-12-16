module

public import BitTapePackQueueTravel

@[expose] public section

/-! The public queue on the exact reader, with the untouched suffix.
The final answer has a plain binary divisor tape or the chronological
pivot entries required for the subsequent archive and matrix scans. -/
namespace BitTape.Packing.Queue
open BitXCode (T num)
open TreeIO (tape width state)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open ReachedAuxiliaryPivot (Returned)
open BitTape.Compact (bin)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 56000
variable {N s : ℕ}

open BitPublicPivotCursor (fields queue)
open SmallFactorStreamedTrials (thenRead ret transform)
open PrivateFactorSearchLoop (consReturned)
variable {P : Draw.Block Pair.Port} {ctx : T} {M K n : ℕ} {bits tail : List Bool}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {S : BitAuxiliaryNumberSchedule.Schedule}
  {xs : List LateAuxiliaryOrderedPivot.Draw}
  {setup : Fin xs.length→Outcome N (FieldIncidences.Form (n+2))}
  {bad : Fin xs.length→ℤ} {ps : List ℕ} {o : Returned N xs.length}

def block (P : Draw.Block Pair.Port) :=
  exportLink.drawSub (((lap P).again .src).seq Finish.block.draw)

def price (M K n : ℕ) := charge M K n+1+1+(n*(M+1)+2)

theorem price_mono (M K : ℕ) : Monotone (price M K) := by
  intro r t h
  unfold price charge
  gcongr

theorem price_rate {X : ℕ→Type} {a b : ℝ} {m k n : Cost X}
    (h : Rate 0 m) (c : Rate b k) (r : Rate a n) :
    Rate (a+b) (fun N x=>price (m N x) (k N x) (n N x)) := by
  have q := ((h.add (.c 1)).widen c.sign)
  have u := (((((Rate.c 8).left h).widen c.sign).add c).add ((Rate.c 18).widen c.sign)).add q
  have w := r.mul u
  have g := r.mul q
  have one := (Rate.c (X:=X) 1).widen w.sign
  exact ((w.add one).add one).add (g.add ((Rate.c 2).widen w.sign))

theorem exec (short : width ctx≤M) (next : ∀ p∈ps,width (num p)≤M)
    (paid : ∀ p∈ps,∀ w v rest,fields rh grh N S xs setup bad p w=some (v,rest) →
      ∃ a,w=a++rest ∧ Paid P ctx M K p v a)
    (run : queue rh grh N S xs setup bad ps bits=some (o,tail)) :
    ∃ a,bits=a++tail ∧
      (block P).Exec (initial ctx ps) (output ctx o) a (price M K ps.length) ∧
      (∀ ws,o=.row ws → ∀ r∈ws,width (pivotTree r) ≤ M) := by
  obtain ⟨a,h,ok,r⟩ := travel short next paid run []
  have stop : terminal ctx [] o Reg.src=[] := by cases o <;> rfl
  have y := (r.exit stop).seq (Finish.exec ctx o).draw
  rw [List.append_nil,List.length_nil,Nat.add_zero] at y
  exact ⟨a,h,expose (y.mono (Nat.add_le_add_left (Nat.add_le_add_right ok.1 _) _)),ok.2⟩

end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.exec
#print axioms BitTape.Packing.Queue.price_rate
