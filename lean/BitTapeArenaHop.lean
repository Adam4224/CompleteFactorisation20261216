module

public import BitTapeArenaMeter

@[expose] public section

namespace BitTape.Arena.Meter
open BitXHeap (Program Op)
variable {r l : ℕ} {P : Program r l} {m u : Store (Stack r) Cell}
    {q j : Fin l} {bs : List Bool} {n : ℕ}
set_option maxHeartbeats 2400000

theorem perform {op : Op r l} (e : P.code q=op)
    {t : Store (Stack r) Cell} {k : ℕ}
    (b : Bool) (h : (code op).Exec m t k)
    (next : ((branch op (peek t)).2 b).1=some j)
    (bits : (if (branch op (peek t)).1 then [b] else [])=bs)
    (heads : ∀ i, (((branch op (peek t)).2 b).2 i).act (t i)=u i) (f : ℕ) :
    (ctrl P).Path (some (q,true)) (filled f m) (some (entry j)) (filled f u) bs (k+1) := by
  subst op
  apply (ctrl P).jump (q:=(q,true)) (y:=filled f t) b (lift_run f h)
  · have z := congrArg (Option.map entry) next
    cases opEq : P.code q <;> rw [opEq] at z <;> simp only [ctrl,opEq] <;> exact z
  · exact bits
  · rintro (_|i)
    · rfl
    · cases opEq : P.code q <;> rw [opEq] at heads <;> simp only [ctrl,opEq] <;> exact heads i

theorem hop (g : Hop P (some q) m (some j) u bs n) (f : ℕ) :
    (ctrl P).Path (some (entry q)) (filled (f+1) m) (some (entry j)) (filled f u) bs (2+n) := by
  cases g with
  | @jump _ op e _ t _ k _ _ b h next bits heads =>
    have a : endBit (P.code q)=none := by
      rw [e]
      cases op <;> first | rfl | cases next
    exact (enter P q m f a).trans (perform e b h next bits heads f)

end BitTape.Arena.Meter
#print axioms BitTape.Arena.Meter.hop
