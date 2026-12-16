module

public import BitZClockMachine

@[expose] public section

/-! Uniform physical price bounds when both binary cutoffs vary. The
degree is chosen once, before the input or the dovetail round. -/
namespace BitZClock
open BitXCode BitXHeap BitYFeasible
open BitYParameters (Query)
open BitYBatch (pack size_pack)
set_option maxHeartbeats 2400000

section
variable {S : Type} {w u b j f : S → ℕ}

theorem local_prices (r : ℕ) (h : Small w u) :
    Small w (fun x => sweepMax r (u x)) ∧ Small w (fun x => clearMax r (u x)) ∧
    Small w (fun x => stepMax r (u x)) := by
  have hs : Small w (fun x => sweepMax r (u x)) :=
    (h.add (.const 1)).mul ((Small.const 128).mul
      ((Small.const 1).add ((Small.const (r+64)).mul (h.add (.const 1)))))
  have ht : Small w (fun x => slotMax r (u x)) :=
    (((Small.const 2).mul h).add (.const 1)).mul (hs.add
      ((Small.const 1).add (((Small.const 3).mul h).add (.const 1))))
  have h8 := (Small.const 8).mul hs
  exact ⟨hs,h8.add ht,h8.add (((Small.const 2).mul ht).add (.const 1))⟩

theorem setup_price (hu : Small w u) (hb : Small w b) (hj : Small w j) (hf : Small w f) :
    Small w (fun x => price (u x) (b x) (j x) (f x)) := by
  obtain ⟨hs,hc,ht⟩ := local_prices 32 hu
  have mount := (((Small.const 32).add hu).add (.const 1)).mul ((Small.const 8).mul hs)
  exact (((mount.add (((hb.add hj).add (.const 1)).mul hc)).add
    ((hf.add (.const 1)).mul ht)).add ((hu.add (.const 3)).mul ht)).add
    ((((hb.add hj).add hf).add (.const 1)).mul hc)

theorem body_price (r : ℕ) (hb : Small w b) (hj : Small w j) (hf : Small w f) :
    Small w (fun x => Q r (b x) (j x) (f x) + D r (b x+j x+f x+1)) := by
  have hu := (((hb.add hj).add hf).add (.const 1))
  obtain ⟨hs,hc,ht⟩ := local_prices r hu
  have h8 := (Small.const 8).mul hs
  have mount := (((Small.const r).add hu).add (.const 1)).mul h8
  have initial := ((hb.add hj).add (.const 1)).mul hc
  exact ((((mount.add initial).add initial).add
    ((hb.add (.const 1)).mul h8)).add (ht.add hc))

end

abbrev scale := BitYParameters.width

theorem digits : Small scale (fun s => s.N.size) := BitYParameters.size.width
theorem kbits : Small scale (fun s => s.k.size) := BitYParameters.index.width

theorem input_bits : Small scale (fun s => (pack s.k 0).size) := by
  simp only [size_pack]
  exact (((Small.const 2).mul kbits).add (.const _)).add (.const 2)

theorem clock_bound (p : T) (d : ℕ) : Small scale (fun s => budget p d s.N s.k) := by
  have head := (((Small.const (BitXCursor.Heap.mountOps p).length).add
    ((Small.const 9).mul digits)).add ((Small.const 11).mul kbits)).add (.const 15)
  exact ((head.add (.const 12)).add (.const 8)).add
    (((Small.const 93).mul ((Small.scale.add (.const 2)).pow d)).add (.const 6))

end BitZClock
