module

public import BitGenusThetaMixedDifference

@[expose] public section

/-! Exchange a positive integer between the two arguments of a mixed difference. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
variable {H K : Type} [AddCommGroup H] [Field K] (q : H →+ G)
variable (W : Submodule K (T.S → K)) (f g : H → K)
variable {T q W f g}
namespace Usually
variable {P R : H → Prop}

theorem both (a : T.Usually q P) (b : T.Usually q R) :
    T.Usually q (fun x => P x ∧ R x) := by
  unfold Usually at *
  exact (a.both b).mono fun _ h x e => ⟨h.1 x e,h.2 x e⟩

theorem shift (a : T.Usually q P) (v : H) : T.Usually q (fun x => P (x+v)) := by
  unfold Usually at *
  exact (a.shift (q v)).mono (fun _ h x e => h _ (by rw [map_add,e,add_comm]))

theorem mono (a : T.Usually q P) (h : ∀ x, P x → R x) : T.Usually q R := by
  unfold Usually at *
  exact a.mono (fun _ t x e => h _ (t x e))

theorem some (a : T.Usually q P) (sur : Function.Surjective q) (rich : T.Rich) : ∃ x, P x := by
  unfold Usually at a
  obtain ⟨z,t⟩ := a.some rich
  obtain ⟨x,e⟩ := sur z
  exact ⟨x,t x e⟩

theorem power {t : K} {v : H} (nt : t ≠ 0)
    (a : T.Usually q (fun x => variation f v x = t)) {n : ℕ} (hn : 0 < n) :
    T.Usually q (fun x => variation f (n • v) x = t^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n;simpa using a
    refine ((ih (by omega)).both (a.shift (n • v))).mono ?_
    rintro x ⟨h,k⟩
    unfold variation at h k ⊢
    have ne : f (x+n • v) ≠ 0 := by
      intro z
      rw [z,div_zero] at k
      exact nt k.symm
    rw [pow_succ',← h,← k,succ_nsmul,← add_assoc,div_mul_div_cancel₀ ne]

end Usually

theorem variation_swap (R : H → K) (h k x : H) :
    variation (variation R h) k x = variation (variation R k) h x := by
  unfold variation
  rw [add_right_comm x k h,div_div_div_comm]

namespace Evaluation
variable (E : T.Evaluation q W f) (E' : T.Evaluation q W g)
include E E'

theorem exchange (sys : T.System W) (sur : Function.Surjective q)
    (rich : T.Rich) (h k : H) {n : ℕ} (hn : 0 < n) :
    ∃ x : H, variation (variation (g/f) h) (n • k) x =
      variation (variation (g/f) k) (n • h) x ∧
      variation (variation (g/f) h) (n • k) x ≠ 0 := by
  obtain ⟨t,nt,u⟩ := E.mixed E' sys sur rich h k
  have v : T.Usually q (fun x => variation (variation (g/f) k) h x = t) :=
    u.mono fun x e => (variation_swap _ _ _ _).trans e
  obtain ⟨x,a,b⟩ := ((u.power nt hn).both (v.power nt hn)).some sur rich
  exact ⟨x,a.trans b.symm,a.trans_ne (pow_ne_zero _ nt)⟩

end Evaluation
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.Evaluation.exchange
