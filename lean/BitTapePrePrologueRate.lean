module

public import BitTapePrePrologue

@[expose] public section

/-! The numerical stage and trial limits are emitted in binary.
Their bit lengths and the two metered evaluator bills are polynomial. -/
noncomputable section
namespace BitTape.PrePrologue
open BitXCode BitYFeasible
open BitXCursor.Heap (mountOps)

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

private theorem bitWidth (b : Bool) : TreeIO.width (.bit b)≤3 := by cases b <;> decide

theorem bitsWidth (xs : List Bool) : TreeIO.width (.bits xs)≤4*xs.length+1 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    change TreeIO.width (.pair (.bit b) (.bits xs))≤4*(xs.length+1)+1
    rw [TreeIO.pair_width]
    have h := bitWidth b
    omega

theorem numWidth (N : ℕ) : TreeIO.width (num N)≤4*N.size+1 := by
  have h := bitsWidth (BitXHeap.encode N.size N)
  rwa [BitXHeap.encode_length] at h

theorem payload_width {N : ℕ} (pos : 0<N) : TreeIO.width (payload N)≤8*N.size+7 := by
  have a := numWidth N
  have d := numWidth (bound N)
  have b : (bound N).size≤N.size+1 := BitYPre.stage_width pos
  rw [payload,TreeIO.pair_width]
  omega

theorem trials_width {N : ℕ} (pos : 0<N) : (trials N).size≤3*N.size+1 := by
  rw [←trial_eq pos]
  exact BitYPre.preliminary_trial_width pos

private theorem fuel_small {S : Type} {w N n : S → ℕ} (p : T)
    (x : Small w (fun s => (N s).size)) (c : Small w n) :
    Small w (fun s => BitZGate.fuel p (N s) 0 (n s)) := by
  have floor := (((((Small.const (mountOps p).length).add ((Small.const 9).mul x)).add
    (.const (11*(0:ℕ).size))).add (.const 15)).add (.const 12)).add (.const 8)
  exact floor.add (((Small.const 93).mul c).add (.const 6))

abbrev Domain := {N : ℕ // 1<N}
def scale (s : Domain) := s.val.size

private theorem power_small : Small scale (fun s=>powerPrice s.val) := by
  have b : Small scale (fun s=>s.val.size) := Small.scale
  have pp : Small scale (fun s=>powerVisits s.val) :=
    (BitYPre.powerSearch_small b).add (.const 16)
  have fw : Small scale (fun s=>(divisor s.val).size) :=
    b.mono fun s => Nat.size_le_size (divisor_le s.val)
  have f : Small scale (fun s => BitZGate.fuel powerCode s.val 0 (powerVisits s.val)) :=
    fuel_small (N:=Subtype.val) (n:=fun s : Domain => powerVisits s.val) powerCode b pp
  unfold powerPrice
  exact Pair.price_small (N:=Subtype.val) (k:=fun _ => 0) (a:=fun s => divisor s.val) (b:=fun _ => 0)
    b (.const _) f fw (.const _)

private theorem schedule_small : Small scale (fun s=>schedulePrice s.val) := by
  have b : Small scale (fun s=>s.val.size) := Small.scale
  have w : Small scale (fun s=>TreeIO.width (payload s.val)) :=
    (((Small.const 8).mul b).add (.const 7)).mono
      (fun s => payload_width (Nat.zero_lt_of_lt s.property))
  have tw : Small scale (fun s=>(trials s.val).size) :=
    (((Small.const 3).mul b).add (.const 1)).mono
      (fun s=>trials_width (Nat.zero_lt_of_lt s.property))
  have sw : Small scale (fun s=>(TreeIO.token (payload s.val)).size) := by
    simpa only [TreeIO.size] using w
  have sv : Small scale (fun s=>scheduleVisits s.val) :=
    (((b.add (.const 2)).pow (BitYSeed.exp BitYPre.pre_schedule_fast)).add
      ((Small.const 40).mul w)).add (.const 32)
  have f : Small scale (fun s => BitZGate.fuel scheduleCode s.val 0 (scheduleVisits s.val)) :=
    fuel_small (N:=Subtype.val) (n:=fun s : Domain => scheduleVisits s.val) scheduleCode b sv
  unfold schedulePrice
  exact Pair.price_small (N:=Subtype.val) (k:=fun _=>0) (a:=fun s=>TreeIO.token (payload s.val))
    (b:=fun s=>trials s.val) b (.const _) f sw tw

theorem price_small : Small scale (fun s=>price s.val) :=
  (power_small.add (.const 1)).add schedule_small

theorem uniform_stack : ∃ e : ℕ, ∀ N, 1<N → price N≤(N.size+2)^e := by
  obtain ⟨e,h⟩ := price_small
  exact ⟨e,fun N big => h ⟨N,big⟩⟩

theorem uniform :
    ∃ e : ℕ, ∀ N, 1<N → block.Paid (input N) (output N) (2*(N.size+2)^e) := by
  obtain ⟨e,h⟩ := uniform_stack
  refine ⟨e,fun N big => ?_⟩
  have r := exec big
  have bound : price N≤(N.size+2)^e := h N big
  exact (r.mono bound).paid

end BitTape.PrePrologue
#print axioms BitTape.PrePrologue.uniform
