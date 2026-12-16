module

public import BitFlagScanVolume

@[expose] public section

/-! A priced scan of the actual private and pivot rows. Each row reads
its own field parameters. The common bound is the maximum of their
individual bit counts, with a floor of three for matrix tags. -/
namespace BitFlagScan
open NativeMixedLedger (Family)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- The list scan keeps a maximum and bills the comparison on each link. -/
def peak {α : Type} (f : α → Meter) : List α → ℕ × ℕ
  | [] => (3,tick 3)
  | x::xs =>
    let here := f x
    let tail := peak f xs
    let n := max here.bits tail.1
    (n,here.work+tail.2+tick n)

theorem peak_spec {α : Type} (f : α → Meter) (xs : List α) :
    3 ≤ (peak f xs).1 ∧ ∀ x ∈ xs, (f x).bits ≤ (peak f xs).1 := by
  induction xs with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons a xs ih =>
    rw [peak]
    refine ⟨ih.1.trans (le_max_right _ _),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|later
    · exact le_max_left _ _
    · exact (ih.2 x later).trans (le_max_right _ _)

theorem peak_work {α : Type} (f : α → Meter) (xs : List α) (n : ℕ)
    (h : (peak f xs).1 ≤ n) :
    (peak f xs).2 ≤ xs.length*((n+1)*tick n)+tick n := by
  induction xs with
  | nil => simpa only [peak,List.length_nil,zero_mul,zero_add] using tick_mono h
  | cons a xs ih =>
    have both : (f a).bits ≤ n ∧ (peak f xs).1 ≤ n := max_le_iff.mp h
    have head := (f a).bound.trans (Nat.mul_le_mul both.1 (tick_mono both.1))
    apply (Nat.add_le_add (Nat.add_le_add head (ih both.2)) (tick_mono h)).trans_eq
    rw [List.length_cons]
    ring

variable {N raw s : ℕ}

/-- Pair of maximum row volume and the scalar work of the traversal. -/
def scan (F : Family N s) (rows : Returned raw) (pivots : PivotRows s) : ℕ × ℕ :=
  let a := peak (fun x => row F none x.2) rows
  let b := peak (fun x => row F (some x.2.1) [(x.1,x.2.2)]) pivots
  let n := max a.1 b.1
  (n,a.2+b.2+tick n)

def scanCap (A m n : ℕ) := (A+1)*(m*((n+1)*tick n)+3*tick n)

def cap (A m n : ℕ) :=
  BitFlagArchiveProfile.budget A m (BitFlagEmitterProfile.outputCount n n) n
    (BitFlagEmitterProfile.cap A n n n n)

theorem price_le (A : ℕ) (F : Family N s) (rows : Returned raw) (pivots : PivotRows s)
    (n : ℕ) (h : (scan F rows pivots).1 ≤ n) :
    (A+1)*(scan F rows pivots).2 ≤ scanCap A (rows.length+pivots.length) n := by
  unfold scanCap
  apply Nat.mul_le_mul_left
  unfold scan at h ⊢
  dsimp only at h ⊢
  obtain ⟨pa,pb⟩ := max_le_iff.mp h
  apply (Nat.add_le_add (Nat.add_le_add (peak_work _ _ n pa) (peak_work _ _ n pb))
    (tick_mono h)).trans_eq
  ring

theorem price (A : ℕ) (F : Family N s) (rows : Returned raw) (pivots : PivotRows s) :
    (A+1)*(scan F rows pivots).2 ≤
      scanCap A (rows.length+pivots.length) (scan F rows pivots).1 :=
  price_le A F rows pivots _ le_rfl

theorem actual_le (A : ℕ) (F : Family N s) (rows : Returned raw) (pivots : PivotRows s)
    (n : ℕ) (h : (scan F rows pivots).1 ≤ n) :
    (BitFlagMountedCall.build A F rows pivots).2 ≤ cap A (rows.length+pivots.length) n := by
  unfold scan at h
  dsimp only at h
  obtain ⟨pa,pb⟩ := max_le_iff.mp h
  have tags := (peak_spec _ _).1.trans pa
  apply BitFlagArchiveProfile.actual A F rows pivots _ _ _ _ tags le_rfl
  · intro x hx
    exact room A F none x.2 true n tags (((peak_spec _ rows).2 x hx).trans pa)
  · intro x hx
    exact room A F (some x.2.1) [(x.1,x.2.2)] false n tags
      (((peak_spec _ pivots).2 x hx).trans pb)

theorem actual (A : ℕ) (F : Family N s) (rows : Returned raw) (pivots : PivotRows s) :
    (BitFlagMountedCall.build A F rows pivots).2 ≤
      cap A (rows.length+pivots.length) (scan F rows pivots).1 :=
  actual_le A F rows pivots _ le_rfl

end BitFlagScan
set_option linter.hashCommand false in
#print axioms BitFlagScan.actual
set_option linter.hashCommand false in
#print axioms BitFlagScan.price
