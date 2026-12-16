module

public import BitYBackendRate

@[expose] public section

/-! A zero-rate bound can be transferred to any index family, including
sizes with no reached call. Take the least integer bound whenever one
exists. An arbitrary fixed positive slack suffices to show eventual
existence and every positive slack bounds the least such integer. -/
namespace BitYScalar
open BitYBackend Filter Real IntegerInputScales

theorem uniform_rate {X Y : ℕ → Type} {f : Cost X} (h : Rate 0 f) :
    ∃ b : ℕ → ℕ, Rate (X:=Y) 0 (fun N _ => b N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N, f N x ≤ b N := by
  classical
  let bounded (N : ℕ) := ∃ m : ℕ, ∀ x : X N, f N x ≤ m
  let b (N : ℕ) := if hb : bounded N then Nat.find hb else 0
  refine ⟨b,⟨le_rfl,fun η pos => ?_⟩,?_⟩
  · filter_upwards [h.bound η pos] with N le
    intro _
    let t := exp ((0+η)*H N)
    have cap : ∀ x : X N, f N x ≤ ⌊t⌋₊ := fun x => Nat.le_floor (le x)
    have ok : bounded N := ⟨_,cap⟩
    simp only [b,dif_pos ok]
    exact (Nat.cast_le.mpr (Nat.find_min' ok cap)).trans (Nat.floor_le (exp_pos _).le)
  · filter_upwards [h.bound 1 one_pos] with N le
    have ok : bounded N := ⟨⌊exp ((0+1)*H N)⌋₊,fun x => Nat.le_floor (le x)⟩
    simp only [b,dif_pos ok]
    exact Nat.find_spec ok

end BitYScalar
#print axioms BitYScalar.uniform_rate
