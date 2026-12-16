module

public import BitYGaussianPrice

@[expose] public section

/-! Exact suffix and uniform width of every returned coefficient.
The bound covers missing entries and reads beyond the end of the tape. -/
namespace BitYGaussian
open RoughDyadicCoefficientCursor DyadicCoefficientDraw FiniteGaussianCost
open KalaiExactCoin (readWord value Word)
set_option maxRecDepth 18000
set_option maxHeartbeats 3100000

def Used (w t : List Bool) (k : ℕ) := ∃ u, w = u ++ t ∧ u.length ≤ k

variable {w t z : List Bool} {a b σ j : ℕ}

theorem Used.zero (w : List Bool) : Used w w 0 := ⟨[],rfl,le_rfl⟩
theorem Used.mono (h : Used w t a) (l : a ≤ b) : Used w t b := by
  obtain ⟨u,eq,le⟩ := h
  exact ⟨u,eq,le.trans l⟩
theorem Used.add (h : Used w t a) (g : Used t z b) : Used w z (a+b) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := g
  exact ⟨u++v,(List.append_assoc _ _ _).symm,by simpa using Nat.add_le_add hu hv⟩

theorem word_used {k : ℕ} {v : Word k} (h : readWord k w = some (v,t)) : Used w t k := by
  induction k generalizing w with
  | zero => cases h; exact Used.zero _
  | succ k ih =>
    cases w with
    | nil => cases h
    | cons x xs =>
      rw [readWord] at h
      cases u : readWord k xs with
      | none => rw [u] at h; cases h
      | some p =>
        obtain ⟨y,s⟩ := p
        rw [u] at h
        cases h
        obtain ⟨r,eq,le⟩ := ih u
        exact ⟨x::r,by simp [eq],Nat.succ_le_succ le⟩

def cap (σ j : ℕ) := rankWidth σ j + bits j
def legal (σ j : ℕ) (v : Option ℤ) := (v.getD 0).natAbs ≤ radius σ j

theorem trial_out {v : Option ℤ} (h : trialCursor σ j w = some (v,t)) :
    Used w t (cap σ j) ∧ legal σ j v := by
  unfold trialCursor at h
  cases m : readWord (rankWidth σ j) w with
  | none => rw [m] at h; cases h
  | some p =>
    obtain ⟨x,s⟩ := p
    rw [m] at h
    dsimp only [Option.bind] at h
    by_cases ok : value (rankWidth σ j) x < 2*radius σ j+1
    · rw [ite_eq_left ok] at h
      cases n : readWord (bits j) s with
      | none => rw [n] at h; cases h
      | some p =>
        obtain ⟨y,u⟩ := p
        rw [n] at h
        dsimp only [Option.map] at h
        split at h
        · cases h
          exact ⟨(word_used m).add (word_used n),by simp only [legal,Option.getD_some,addressed]; omega⟩
        · cases h
          exact ⟨(word_used m).add (word_used n),by simp [legal]⟩
    · rw [ite_eq_right ok] at h
      cases h
      exact ⟨(word_used m).mono (Nat.le_add_right _ _),by simp [legal]⟩

theorem scalar_out {k : ℕ} {v : Option ℤ} (h : scalarCursor σ j k w = some (v,t)) :
    Used w t (k*cap σ j) ∧ legal σ j v := by
  induction k generalizing w with
  | zero => cases h; exact ⟨(Used.zero _).mono (Nat.zero_le _),by simp [legal]⟩
  | succ k ih =>
    rw [scalarCursor] at h
    cases step : trialCursor σ j w with
    | none => rw [step] at h; cases h
    | some p =>
      obtain ⟨x,s⟩ := p
      rw [step] at h
      obtain ⟨le,hx⟩ := trial_out step
      rw [Nat.succ_mul,add_comm]
      cases x with
      | none =>
        obtain ⟨l,r⟩ := ih (w:=s) h
        exact ⟨le.add l,r⟩
      | some y =>
        cases h
        exact ⟨le.mono (Nat.le_add_right _ _),hx⟩

theorem vector_out {d : ℕ} {xs : List (Option ℤ)} (h : run σ j d w = some (xs,t)) :
    Used w t (d*(j^24*cap σ j)) ∧ xs.length=d ∧
      ∀ i, (BitYSetup.Field.Guard.read xs i).natAbs.size ≤ (radius σ j).size := by
  induction d generalizing w xs with
  | zero =>
    cases h
    exact ⟨(Used.zero _).mono (Nat.zero_le _),rfl,fun i => by simp [BitYSetup.Field.Guard.read]⟩
  | succ d ih =>
    rw [run] at h
    cases p : scalarCursor σ j (j^24) w with
    | none => rw [p] at h; cases h
    | some a =>
      obtain ⟨x,s⟩ := a
      rw [p] at h
      dsimp only [Option.bind] at h
      cases q : run σ j d s with
      | none => rw [q] at h; cases h
      | some b =>
        obtain ⟨ys,z⟩ := b
        rw [q] at h
        cases h
        obtain ⟨hp,hx⟩ := scalar_out p
        obtain ⟨hq,len,lim⟩ := ih q
        rw [Nat.succ_mul,add_comm]
        refine ⟨hp.add hq,by simp [len],?_⟩
        rintro (_ | i)
        · exact Nat.size_le_size hx
        · exact lim i

end BitYGaussian
#print axioms BitYGaussian.vector_out
