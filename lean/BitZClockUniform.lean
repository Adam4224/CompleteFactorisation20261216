module

public import BitZClockPrice
public import BitZPrice

@[expose] public section

/-! A fixed exponent suffices on every input and every index. The
generator uses one polynomial counter both for the evaluation cap and
for sizing the output buffers. -/
namespace BitZClock
open BitXCode BitXHeap BitYFeasible
open BitYParameters (Query)
open BitYBatch (pack)
open BitYCutoff (f g)
set_option maxHeartbeats 2200000

def cap (d N k : ℕ) := (N.size+k+2)^d
def span (d N k : ℕ) := 2*cap d N k+1

def build (p : T) (d N k : ℕ) (m : RAM) :=
  generate p (span d N k) N (pack k 0) (cap d N k) m

def Works (p : T) (d : ℕ) : Prop :=
  ∀ (N k : ℕ), 0 < N → ∀ m,
    Generated (span d N k) N (pack k 0) (cap d N k)
      (BitZPrice.index k N) (f k N) (build p d N k m)

theorem fixed : ∃ p d, Works p d := by
  obtain ⟨p,c,eval⟩ := steps
  have widths := BitYParameters.packed_index.width.add BitYParameters.timeout.width
  obtain ⟨d,hd⟩ := ((clock_bound p c).max (digits.add input_bits)).max widths
  refine ⟨p,d,fun N k pos m => ?_⟩
  obtain ⟨t,path,label,result⟩ := eval N k pos
  have bound : max (max (budget p c N k) (N.size + (pack k 0).size))
      ((pack k (g k N)).size + (f k N).size) ≤ cap d N k := hd ⟨N,k,pos⟩
  simp only [max_le_iff] at bound
  exact correct (path.weaken bound.1.1) label result
    (by unfold span; omega) (by unfold span; omega) m

def clockFee (d N k : ℕ) := price (span d N k) N.size (pack k 0).size (cap d N k)

noncomputable def attemptFee (N k : ℕ) :=
  Q 32 N.size (BitZPrice.index k N).size (f k N).size +
    D 32 (BitXHeap.width N (BitZPrice.index k N) (f k N))

theorem cap_small (d : ℕ) : Small scale (fun s => cap d s.N s.k) := ⟨d,fun _ => le_rfl⟩

theorem span_small (d : ℕ) : Small scale (fun s => span d s.N s.k) :=
  ((Small.const 2).mul (cap_small d)).add (.const 1)

theorem clock_small (d : ℕ) : Small scale (fun s => clockFee d s.N s.k) :=
  setup_price (span_small d) digits input_bits (cap_small d)

theorem attempt_small : Small scale (fun s => attemptFee s.N s.k) :=
  body_price 32 digits BitYParameters.packed_index.width BitYParameters.timeout.width

theorem uniform :
    ∃ p d e, Works p d ∧ ∀ (N k : ℕ), 0 < N → ∀ m,
      (build p d N k m).log.price 32 (span d N k) + attemptFee N k ≤ (N.size+k+2)^e := by
  obtain ⟨p,d,h⟩ := fixed
  obtain ⟨e,le⟩ := (clock_small d).add attempt_small
  exact ⟨p,d,e,h,fun N k pos m => (Nat.add_le_add_right (h N k pos m).charge _).trans
    (le ⟨N,k,pos⟩)⟩

end BitZClock

set_option linter.hashCommand false in
#print axioms BitZClock.uniform
