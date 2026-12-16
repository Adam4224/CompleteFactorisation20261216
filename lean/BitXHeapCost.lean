module

public import BitXHeapRun
public import BitXStop

@[expose] public section

/-!
Complete pathwise charge, from binary input installation through cleanup,
for every finite program, allowance and word. The returned ledger includes
the last probe, verification and all erasures. The path index below comes
from the unbounded logical program, independent of the simulation width.
-/
namespace BitXHeap
open BitEpochCostCutoff
set_option autoImplicit false
local infixr:65 " ;; " => Traffic.seq

variable {r l : ℕ}

def runRAM (P : Program r l) (N k f : ℕ) (bits : Word) (m : RAM) : Receipt :=
  let w := width N k f
  let u := init w P N k m
  let t := execute w P (encode w f) u bits
  let z := clear w t.top t.mem
  {t with mem := z.1, log := mount r w N.size k.size ;; t.log ;; z.2}

def cost (P : Program r l) (N k f : ℕ) (bits : Word) : ℕ :=
  (runRAM P N k f bits (fun _ => false)).log.price r (width N k f)

structure Sound (r N k f : ℕ) (bits : Word) (b : Bill ℕ) (a : Receipt) : Prop where
  same : a.bill = b
  tail : a.tail = bits.drop b.draws
  cleanup : ∃ n ≤ N.size + k.size + b.paid, a.top = encode (width N k f) n ∧
    ∀ j ≤ n, ∀ i ∈ keys (width N k f) (encode (width N k f) j), a.mem i = false
  price : a.log.price r (width N k f) ≤ Q r N.size k.size f.size +
    (1 + b.paid) * D r (width N k f)

theorem sound (P : Program r l) (N k f : ℕ) (bits : Word) (m : RAM) :
    Sound r N k f bits (run (step P) f f (start P N k) bits) (runRAM P N k f bits m) := by
  let w := width N k f
  let s := start P N k
  let u := init w P N k m
  let t := execute w P (encode w f) u bits
  let b := run (step P) f f s bits
  have cap : N.size + k.size + f + 1 < 2^w := width_room N k f
  obtain ⟨valid,sz⟩ := start_valid P N k
  have h : Agrees r w N.size s.top bits b t :=
    simulate P f bits (start_sim _ _ _ _ (by omega)) valid (by rw [sz]; omega) (by omega)
  obtain ⟨n,le,eq⟩ := h.space
  change s.top = N.size + k.size at sz
  rw [sz] at le
  have paid : b.paid ≤ f := by unfold b; rw [run_trace]; exact (within _ _).2
  have hn : n < 2^w := by omega
  obtain ⟨zero,erase⟩ := clear_account r hn t.mem
  rw [← eq] at zero erase
  let z := clear w t.top t.mem
  change Sound _ _ _ _ _ b
    {t with mem := z.1, log := mount r w N.size k.size ;; t.log ;; z.2}
  refine ⟨?_,h.tail,⟨n,le,eq,?_⟩,?_⟩
  · have hz : z.2.draws = 0 := zero
    simp only [Receipt.bill,Traffic.draws,hz,mount_draws,Nat.add_zero,Nat.zero_add]
    exact h.same
  · intro j hj i hi
    change z.1 i = false
    unfold z
    rw [eq]
    exact clear_inside hn _ hj hi
  · have initPrice := mount_le r w N.size k.size
    have bodyPrice := h.price
    have clearPrice : z.2.price r w ≤ (N.size+k.size+1+b.paid) * clearMax r w :=
      erase.trans (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.add_mul] at clearPrice
    change (mount r w N.size k.size ;; t.log ;; z.2).price r w ≤
      (r+w+1)*(8 * sweepMax r w) + (N.size+k.size+1)*clearMax r w +
      (N.size+k.size+1)*clearMax r w + (N.size+1)*(8 * sweepMax r w) +
      (1+b.paid) * D r w
    rw [Traffic.price,Traffic.price,D,Nat.mul_add,Nat.add_comm 1 b.paid,
      Nat.succ_mul b.paid (clearMax r w)]
    omega

theorem cost_bound (P : Program r l) (N k f : ℕ) (bits : Word) :
    cost P N k f bits ≤ Q r N.size k.size f.size +
      (1 + (run (step P) f f (start P N k) bits).paid) *
        D r (N.size + k.size + f.size + 1) :=
  (sound P N k f bits (fun _ => false)).price

theorem cost_f (P : Program r l) (N k f : ℕ) (bits : Word) :
    cost P N k f bits ≤ Q r N.size k.size f.size +
      (1 + f) * D r (N.size + k.size + f.size + 1) := by
  apply (cost_bound _ _ _ _ _).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  rw [run_trace]
  exact (within _ _).2

theorem cost_min {P : Program r l} {N k : ℕ} {tr : List (Option Bool)} {a : Option ℕ}
    (path : BitXStop.Path (step P) (start P N k) tr a) (f : ℕ) (z : Word) :
    cost P N k f (BitXStop.coins tr ++ z) ≤ Q r N.size k.size f.size +
      (1 + min tr.length f) * D r (N.size + k.size + f.size + 1) := by
  have h := cost_bound P N k f (BitXStop.coins tr ++ z)
  have e := (path.same_word f z).1
  unfold BitXStop.bill at e
  rw [e,min_comm] at h
  exact h

end BitXHeap

set_option linter.hashCommand false in
#print axioms BitXHeap.sound
set_option linter.hashCommand false in
#print axioms BitXHeap.cost_min
