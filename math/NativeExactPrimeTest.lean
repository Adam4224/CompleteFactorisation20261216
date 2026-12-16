module

public import NativeEulerWitness
public import PhysicalRationalClock
public import NativeProbeOperational

@[expose] public section

/-! Astra 6.2. The bounded executable prime test satisfies the exact
Boolean interface used by the physical rational and probe samplers. -/
namespace NativeExactPrimeTest
open NativeEulerJacobi

theorem existsClock (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℕ,0<C ∧ ∀ n,test C n=true ↔ n.Prime := by
  obtain ⟨C,cp,oracle⟩ := NativeEulerLiar.bound_of_proper rh grh
  refine ⟨C,cp,exact_of_witness (C:=C) ?_⟩
  intro n nl odd np
  have npos : 0<n := by omega
  letI : NeZero n := ⟨npos.ne'⟩
  exact oracle n npos (by omega) (NativeEulerWitness.odd_composite nl odd np)

theorem rationalClock (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℕ,0<C ∧ ∀ M tQ tr (f : Option (ℕ×ℕ)→ℝ),
      OriginalRationalFieldExecution.uniform (fun t : PhysicalRationalBits.DrawBits M tQ tr =>
        f (PhysicalRationalBits.drawBits (test C) M tQ tr t)) =
        OriginalRationalFieldDraw.finiteMean M tQ tr f := by
  obtain ⟨C,cp,correct⟩ := existsClock rh grh
  exact ⟨C,cp,fun M tQ tr f => PhysicalRationalBits.draw_law (test C) correct M tQ tr f⟩




end NativeExactPrimeTest
