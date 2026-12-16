module

public import BitZControl

@[expose] public section

/-! The supervisor uses a disjoint bank. Its padded local work includes
forming the unary length bound by d fixed nested loops, tagging the
index digits, writing the slot's one-hot counter, padding and comparing
the two clocks, keeping the live slot counter and resetting the root.
The larger heap accesses and all fair bits are charged separately. -/
namespace BitZControl
open BitXCode (T)
open BitXHeap BitZClock BitYFeasible
open PrintedDovetailRound (allowance)
set_option maxHeartbeats 2400000

def bank (d N m k : ℕ) :=
  N.size + m + (BitYBatch.pack k 0).size + span d N k + 8

/-- Eight padded sweeps per check. The repeating bank scans allow
one check per generated position and per loop level. -/
def control (d v : ℕ) : Traffic := .repeat (d+8) (.repeat (v+1) (check v))

def reserve (d N m k : ℕ) :=
  let v := bank d N m k
  (control d v).price 32 v

theorem reserve_bound (d N m k : ℕ) :
    let v := bank d N m k
    reserve d N m k ≤ (d+8)*((v+1)*(8*sweepMax 32 v)) := by
  dsimp only [reserve,control,Traffic.price]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (check_le _ _))

theorem no_draw (d v : ℕ) : (control d v).draws = 0 := by
  simp [control,Traffic.draws]

structure Job extends BitYParameters.Query where
  m : ℕ
  le : k ≤ m

def bits (s : Job) := s.N.size + s.m

theorem grow {g : BitYParameters.Query → ℕ} (h : Small scale g) :
    Small bits (fun s => g s.toQuery) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun s => (hd s.toQuery).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left s.le _) _) _)⟩

theorem reserve_small (d : ℕ) : Small bits (fun s => reserve d s.N s.m s.k) := by
  have hb : Small bits (fun s => bank d s.N s.m s.k) :=
    ((Small.scale.add (grow input_bits)).add (grow (span_small d))).add (.const 8)
  have hs := (local_prices 32 hb).1
  exact ((Small.const (d+8)).mul ((hb.add (.const 1)).mul ((Small.const 8).mul hs))).mono
    fun s => reserve_bound d s.N s.m s.k

def cost (c p : T) (d N m k : ℕ) (w : Word) (ram : RAM) :=
  (build c d N k ram).log.price 32 (span d N k) +
    (activate c p d N m k w ram).charge + (allowance m k+1)*reserve d N m k

theorem uniform_slot {c : T} {d : ℕ} (ok : Works c d) :
    ∃ e : ℕ, ∀ (p : T) (N m k : ℕ) (w : Word) (ram : RAM), 0 < N → k ≤ m →
      cost c p d N m k w ram ≤ allowance m k * (N.size+m+2)^e := by
  have h := (Small.const 2).mul
    (((grow (clock_small d)).add (grow attempt_small)).add (reserve_small d))
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun p N m k w ram pos le => ?_⟩
  have hs : 2*(clockFee d N k + attemptFee N k + reserve d N m k) ≤
      (N.size+m+2)^e := he ⟨⟨N,k,pos⟩,m,le⟩
  have positive : 0 < allowance m k := Nat.pow_pos (by decide)
  have bound := (active_cost ok p N m k w ram pos).1
  have setup : (build c d N k ram).log.price 32 (span d N k) ≤ clockFee d N k :=
    (ok N k pos ram).charge
  unfold cost
  refine le_trans (Nat.add_le_add (Nat.add_le_add
    (setup.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (allowance m k)))) bound) le_rfl) ?_
  rw [← Nat.mul_add,← Nat.mul_add]
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end BitZControl

set_option linter.hashCommand false in
#print axioms BitZControl.uniform_slot
