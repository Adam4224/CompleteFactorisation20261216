module

public import RoughProbeFamilyReader

@[expose] public section

/-! Metered stopped cursors. Failure to read a word still costs its fee.
Rejection pays for the report, and a stopped sequence pays for its last
draw but makes no further calls. Each visited control node costs one. -/
namespace BitProbePaidLoops
open RoughProbeTrialReader RoughProbeFamilyReader
set_option autoImplicit false
set_option maxHeartbeats 1100000

abbrev Run (α : Type*) := Option (Option α × List Bool) × ℕ

section Trials
variable {α β : Type*} (word : List Bool → Option (α × List Bool))
  (fee : ℕ) (report : α → Option β × ℕ)

def first : ℕ → List Bool → Run β
  | 0, bits => (some (none,bits),1)
  | k+1, bits =>
    match word bits with
    | none => (none,fee+1)
    | some (a,tail) =>
      let r := report a
      match r.1 with
      | some y => (some (some y,tail),fee+r.2+1)
      | none =>
        let t := first k tail
        (t.1,fee+r.2+1+t.2)

theorem first_value (k : ℕ) (bits : List Bool) :
    (first word fee report k bits).1 = firstCursor word (fun a => (report a).1) k bits := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    rw [first,firstCursor]
    cases word bits with
    | none => rfl
    | some p =>
      obtain ⟨a,tail⟩ := p
      cases h : (report a).1 <;> simp [h,ih]

theorem first_bound (k : ℕ) (bits : List Bool) (b : ℕ) (h : ∀ a, (report a).2 ≤ b) :
    (first word fee report k bits).2 ≤ k*(fee+b+1)+1 := by
  induction k generalizing bits with
  | zero => simp [first]
  | succ k ih =>
    rw [first,Nat.succ_mul]
    cases word bits with
    | none => simp only; omega
    | some p =>
      obtain ⟨a,tail⟩ := p
      have ra := h a
      have rt := ih tail
      cases e : (report a).1 <;> simp only [e] <;> omega
end Trials

/-- A dependent head may fail before consuming a suffix, reject while
returning a suffix, or succeed and allow the remainder to run. -/
def step {α β γ : Type} (d : Run α) (tail : List Bool → Run β)
    (attach : α → β → γ) : Run γ :=
  match d.1 with
  | none => (none,d.2+1)
  | some (none,last) => (some (none,last),d.2+1)
  | some (some head,rest) =>
    let t := tail rest
    (t.1.map (fun (v,last) => (v.map (attach head),last)),d.2+1+t.2)

private theorem step_value {α β γ : Type} (d : Run α) (tail : List Bool → Run β)
    (attach : α → β → γ) :
    (step d tail attach).1 = d.1.bind fun (a,rest) => match a with
      | none => some (none,rest)
      | some head => (tail rest).1.map fun (v,last) => (v.map (attach head),last) := by
  rcases d with ⟨_|⟨_|head,rest⟩,w⟩ <;> rfl

private theorem step_bound {α β γ : Type} (d : Run α) (tail : List Bool → Run β)
    (attach : α → β → γ) (b : ℕ) (h : ∀ bits, (tail bits).2 ≤ b) :
    (step d tail attach).2 ≤ d.2+1+b := by
  rcases d with ⟨_|⟨_|head,rest⟩,w⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (h rest) _

def seq : (m : ℕ) → {S : Fin m → Type} →
    (∀ i, List Bool → Run (S i)) → List Bool → Run (∀ i, S i)
  | 0, _, _, bits => (some (some (fun i => Fin.elim0 i),bits),1)
  | m+1, _, draw, bits =>
    step (draw 0 bits) (seq m (fun i => draw i.succ)) (fun x => Fin.cases x)

theorem seq_value (m : ℕ) {S : Fin m → Type} (draw : ∀ i, List Bool → Run (S i))
    (bits : List Bool) :
    (seq m draw bits).1 = seqCursor m (fun i xs => (draw i xs).1) bits := by
  induction m generalizing bits with
  | zero => rfl
  | succ m ih =>
    rw [seq,step_value,seqCursor]
    rcases (draw 0 bits).1 with _|⟨_|head,tail⟩
    · rfl
    · rfl
    · simp only [ih]
      rfl

theorem seq_sum (m : ℕ) {S : Fin m → Type} (draw : ∀ i, List Bool → Run (S i))
    (bits : List Bool) (b : Fin m → ℕ) (h : ∀ i xs, (draw i xs).2 ≤ b i) :
    (seq m draw bits).2 ≤ (∑ i, b i)+m+1 := by
  induction m generalizing bits with
  | zero => simp [seq]
  | succ m ih =>
    rw [seq, Fin.sum_univ_succ]
    apply (step_bound _ _ _ _ (fun xs => ih (fun i => draw i.succ) xs
      (fun i => b i.succ) (fun i => h i.succ))).trans
    have hd := h 0 bits
    omega

theorem seq_bound (m : ℕ) {S : Fin m → Type} (draw : ∀ i, List Bool → Run (S i))
    (bits : List Bool) (b : ℕ) (h : ∀ i xs, (draw i xs).2 ≤ b) :
    (seq m draw bits).2 ≤ m*(b+1)+1 := by
  simpa [Nat.mul_add] using seq_sum m draw bits (fun _ => b) h

section Family
variable (m : ℕ) {S : Option (Fin m) → Type} (draw : ∀ i, List Bool → Run (S i))
  (bits : List Bool)

def family : Run (∀ i, S i) :=
  step (draw none bits) (seq m (fun i => draw (some i)))
    (fun head t i => match i with | none => head | some j => t j)

theorem family_value :
    (family m draw bits).1 = optionCursor m (fun i xs => (draw i xs).1) bits := by
  rw [family,step_value,optionCursor]
  rcases (draw none bits).1 with _|⟨_|head,tail⟩
  · rfl
  · rfl
  · simp only [seq_value]
    rfl

theorem family_sum (b : Option (Fin m) → ℕ) (h : ∀ i xs, (draw i xs).2 ≤ b i) :
    (family m draw bits).2 ≤ (∑ i, b i)+m+2 := by
  rw [family,Fintype.sum_option]
  apply (step_bound _ _ _ _ (fun xs => seq_sum m (fun i => draw (some i)) xs
    (fun i => b (some i)) (fun i => h (some i)))).trans
  have hd := h none bits
  omega

theorem family_bound (b : ℕ) (h : ∀ i xs, (draw i xs).2 ≤ b) :
    (family m draw bits).2 ≤ (m+1)*(b+1)+1 := by
  apply (family_sum m draw bits (fun _ => b) h).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,
    smul_eq_mul]
  ring

end Family
end BitProbePaidLoops

set_option linter.hashCommand false in
#print axioms BitProbePaidLoops.first_value
set_option linter.hashCommand false in
#print axioms BitProbePaidLoops.first_bound
set_option linter.hashCommand false in
#print axioms BitProbePaidLoops.family_value
set_option linter.hashCommand false in
#print axioms BitProbePaidLoops.family_sum
