module

public import BitGenusCMLinearGrowth

@[expose] public section

/-! Every two hyperplanes meet on a projective theta group with enough fixed points. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)


open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

include T in
theorem finite_indices : HomRing.FiniteCoords N.coord := by
  refine ⟨Finset.univ.image L.rep,fun i => ?_⟩
  obtain ⟨b,hb⟩ := L.code_eq.mp (L.code_rep (L.code i)).symm
  obtain ⟨a,ha,e⟩ := N.coord_index T (L.rep (L.code i)) b
  refine ⟨_,Finset.mem_image_of_mem L.rep (Finset.mem_univ (L.code i)),a⁻¹,fun x => ?_⟩
  have t := e x
  rw [two_smul,← hb] at t
  rw [t,inv_mul_cancel_left₀ ha]

theorem meets {s : Q L →+ Q L} {q : ℕ} (P : T.model.Power s q)
    (hP : ∀ i, Form q (fun X => P.F X i)) (surj : Function.Surjective fun x => s x - x)
    {J : Type} [Fintype J] {Y : J → T.Surface}
    (fix : ∀ j, P.hom (Y j) = Y j) (inj : Function.Injective Y)
    (big : (4*(q+3)+3)/3 < Fintype.card J)
    {F H : Vec M O → κ O} (u : Form 1 F) (v : Form 1 H) :
    ∃ x : T.Surface, F (T.model.vec x) = 0 ∧ H (T.model.vec x) = 0 := by
  let := residue_closed O
  by_contra! miss
  obtain ⟨n,z⟩ := HomRing.split T.finite_indices u v (D := T.model) miss
  have r : ∀ n m, Model.Rank N.coord n m → m ≤ 256*(n+1)^2 :=
    fun n m low => T.upper (by omega) (Model.Rank.increase T.model T.domain low (by omega))
  obtain ⟨c,hc⟩ := Hilbert.linear r (n := n) (u := fun x => F (N.coord x))
    (v := fun x => H (N.coord x)) z ⟨_,v,fun _ => rfl⟩
  let a := (4*(q+3)+3)/3
  have pull (t) : ∃ b, Model.Pull N.coord s (3*t) (4*(q+3)*t) b := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (N.coord_ne T 0)
    refine ⟨fun x => (N.coord (s x+3 • x) i)^t,?_,fun F h => ?_⟩
    · simpa only [map_zero,smul_zero,add_zero] using pow_ne_zero t hi
    · exact Rep.triples (A := fun x => N.coord (s x-x)) (b := fun x => N.coord (s x+3 • x) i)
        (T.fourPair P hP i) h
  have pa : 0 < a := by unfold a; omega
  apply (not_le.mpr big)
  apply rates pa (c := c*(3*(Fintype.card J+1)+1))
  intro k
  have h := Model.Rank.bound T.regular hP pull surj fix inj (a := a) (by unfold a; omega) k
  apply (hc _ _ h).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have t : 1 ≤ a^k := Nat.pow_pos pa
  nlinarith
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.meets
