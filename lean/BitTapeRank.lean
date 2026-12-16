module

public import BitTapeRankSorted
public import BitTapeMove
public import BitYBackendRate

@[expose] public section

/-! Convert a stream of row flags to dense row-column incidences.
Also provide the sorted distinct keys for other consumers. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

open BitYBackend (Rate Cost)
variable {w : ℕ} {es : List Edge}

def block := assign.seq (Block.clear .prev)
def price (w n : ℕ) := assignFee w n+1+(n*(w+1)+2)

theorem order_le (f : Fit w es) : (order es).length ≤ es.length := by
  rw [←ordered_keys f]
  exact (ks_le _).trans (by simp [byCode])

theorem run (f : Fit w es) (s : es.length<2^w) (h : Ordered es) :
    block.Exec (setup (input w (es.map (fun e=>(e.2,low e.1 w)))) [] (zeros w))
      (setup (input w (es.map (fun e=>(e.1,low ((order es).idxOf e.2) w)))) []
        (Compact.bin (order es).length)) (price w es.length) := by
  have d := assigned f s h
  let out := setup (encoded w (withRank es)) [] (Compact.bin (order es).length)
  have a := d.seq (Block.clear_exec (s:=out) (a:=labels w (order es)) .prev
    rfl rfl (by intro i e;cases i <;> first | rfl | cases (e rfl)))
  rw [lablen] at a
  have b := Nat.mul_le_mul_right (w+1) (order_le f)
  have r := a.mono (show _ ≤ price w es.length by unfold price;omega)
  simpa only [block,out,encoded,Sparse.payloads,withRank,List.map_map,Function.comp_def,
    Prod.fst_swap,Prod.snd_swap] using r

variable {X : ℕ → Type} {a : ℝ} {u v : Cost X}

theorem assign_rate (hu : Rate 0 u) (hv : Rate a v) :
    Rate a (fun N x=>assignFee (u N x) (v N x)) := by
  have c (n : ℕ) := Rate.widen (Rate.c (X:=X) n) hv.sign
  have cells := hv.right ((hu.add hu).add (.c 3))
  have sort := (hu.left (((Rate.c 3).left cells).add (c 3))).add (c 1)
  have reset := (((Rate.c 2).left cells).add (hv.right (hu.add (.c 2)))).add (c 2)
  have each := ((Rate.c 5).left hu).add (.c 7)
  have total := ((((Rate.c 3).left hu).add hu).widen hv.sign).add cells
  have scan := (hv.right each).add ((total.add (hv.right (hu.add (.c 1)))).add (c 7))
  exact (((((sort.add (c 1)).add scan).add (c 1)).add sort).add (c 1)).add reset

theorem cost_rate (hu : Rate 0 u) (hv : Rate a v) :
    Rate a (fun N x=>price (u N x) (v N x)) :=
  ((assign_rate hu hv).add ((Rate.c 1).widen hv.sign)).add
    ((hv.right (hu.add (.c 1))).add ((Rate.c 2).widen hv.sign))

end BitTape.Rank
#print axioms BitTape.Rank.run
#print axioms BitTape.Rank.cost_rate
