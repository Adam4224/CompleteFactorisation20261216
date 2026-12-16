module

public import FairEpochRestarts
public import KalaiCompositeHalving
public import PersistentTrialDivision

@[expose] public section

/-! Astra 6.2. A round tries copies 1 through m in their printed order,
each on the unread bits, then resumes the persistent trial scan. -/
namespace PrintedDovetailRound
open FairStoppedSuffix FairStoppedSuffix.Reader
open PersistentTrialDivision
open KalaiCompositeHalving (proper)

variable {α : Type*}
def miss (v : Option α) : ℝ := if v.isSome then 0 else 1

theorem mean_mono (r : Reader α) {f g : α→ℝ} (h : ∀x,f x≤g x) : r.mean f≤r.mean g := by
  induction r with
  | done x => exact h x
  | draw _ _ l r => exact div_le_div_of_nonneg_right (add_le_add l r) (by norm_num)

theorem bounds (r : Reader (Option α)) : 0≤r.mean miss ∧ r.mean miss≤1 := by
  constructor
  · rw [←mean_const r 0]
    exact mean_mono r (fun a=>by cases a <;> norm_num [miss])
  · rw [←mean_const r 1]
    exact mean_mono r (fun a=>by cases a <;> norm_num [miss])

def first (a b : Reader (Option α)) := a.bind fun x=>match x with
  | some t => .done (some t)
  | none => b

theorem first_miss (a b : Reader (Option α)) :
    (first a b).mean miss=a.mean miss*b.mean miss := by
  rw [first,mean_bind,←mean_mul]
  congr 1
  funext x
  cases x <;> simp [miss,mean]

def copies (slot : ℕ→Reader (Option α)) : List ℕ→Reader (Option α)
  | [] => .done none
  | j::js => first (slot j) (copies slot js)

theorem contains (slot : ℕ→Reader (Option α)) {js : List ℕ} {j : ℕ} (inside : j∈js) :
    (copies slot js).mean miss≤(slot j).mean miss := by
  induction js with
  | nil => simp at inside
  | cons a rest ih =>
    rw [copies,first_miss]
    rcases List.mem_cons.mp inside with rfl|mem
    · simpa using mul_le_mul_of_nonneg_left (bounds (copies slot rest)).2 (bounds (slot j)).1
    · have upper := mul_le_mul_of_nonneg_right (bounds (slot a)).2 (bounds (copies slot rest)).1
      rw [one_mul] at upper
      exact upper.trans (ih mem)

def ids (m : ℕ) := (List.range m).map Nat.succ
def allowance (m j : ℕ) : ℕ := 2^(m-j)

theorem admitted {m j : ℕ} (pos : 0<j) (le : j≤m) : j∈ids m := by
  exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by omega⟩

theorem total (m : ℕ) : (∑ i∈Finset.range m,allowance m (i+1))+1=2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have eq (i : ℕ) : allowance (m+1) (i+1+1)=allowance m (i+1) := by
      unfold allowance
      congr 1
      omega
    simp_rw [eq]
    have firstCost : allowance (m+1) (0+1)=2^m := by simp [allowance]
    rw [firstCost,pow_succ]
    omega

abbrev Factor (N : ℕ) := {d : ℕ // proper N d}

def fallback (N budget : ℕ) (s : Progress) : Option (Factor N) × Progress :=
  match scan N budget s with
  | .searching a => (none,.searching a)
  | .found d =>
    if h : 1<d ∧ d<N ∧ d∣N then (some ⟨d,h⟩,.found d) else (none,.found d)

def round (N m : ℕ) (slot : ℕ→Reader (Option (Factor N))) (s : Progress) :=
  first (copies slot (ids m)) (.done (fallback N (2^m) s).1)

theorem round_miss (N m : ℕ) (slot : ℕ→Reader (Option (Factor N))) (s : Progress)
    {j : ℕ} (positive : 0<j) (reached : j≤m) : (round N m slot s).mean miss≤(slot j).mean miss := by
  rw [round,first_miss]
  have upper := mul_le_mul_of_nonneg_left (bounds (.done (fallback N (2^m) s).1)).2 (bounds (copies slot (ids m))).1
  rw [mul_one] at upper
  exact upper.trans (contains slot (admitted positive reached))

end PrintedDovetailRound
set_option linter.hashCommand false in
#print axioms PrintedDovetailRound.round_miss
