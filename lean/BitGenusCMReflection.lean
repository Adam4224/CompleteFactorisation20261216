module

public import BitGenusCMHalfPeriods

@[expose] public section

/-! The four-variable reflection in the Riemann relations and its translations. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic} (f : L.Section ε)

abbrev Four := Fin 4 → V

def s (z : Four) := half (∑ i, z i)
def r (z : Four) (t : V) : Four := fun i => z i - s z + half t

theorem sum_eq (z : Four) : ∑ i, z i = s z + s z := (twice_half _).symm

theorem s_r (z : Four) (t : V) : s (r z t) = t - s z := by
  have e : ∑ i, r z t i = (t-s z)+(t-s z) := by
    simp only [r,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin]
    rw [sum_eq z,show (4:ℕ) • half t = t+t from by
      rw [show (4:ℕ)=2+2 by rfl,add_smul,two_smul,twice_half]]
    abel
  exact (congrArg half e).trans (half_twice _)

theorem r_r (z : Four) (t w : V) : r (r z t) (w+t) = fun i => z i + half w := by
  funext i
  simp only [r,s_r,half_add]
  rw [show z i - s z + half t - (t - s z) + (half w + half t) =
    z i + half w + (half t + half t) - t by abel,twice_half,add_sub_cancel_right]

theorem s_single (z : Four) (j : Fin 4) (v : V) :
    s (z + Pi.single j v) = s z + half v := by
  simp [s,Pi.single_apply,Finset.sum_add_distrib,half_add]

theorem r_single (z : Four) (j : Fin 4) (t v : V) :
    r (z + Pi.single j v) (t+v) = r z t + Pi.single j v := by
  funext i
  simp only [r,s_single,half_add,Pi.add_apply]
  abel

theorem cross (t v u w : V) :
    phase (t+v) (u+half v) * phase v (w-u+half t) =
      phase v w * phase t u := by
  have diag : phase v (half v) = 1 := by
    rw [phase_formula,half,inner_smul_left,inner_smul_right,map_inv₀,map_ofNat,sub_self,mul_zero,Complex.exp_zero]
  rw [sub_eq_add_neg,phase_add,phase_add',phase_add',phase_add',phase_add',diag,
    phase_neg',← phase_half v t,phase_swap t (half v)]
  field_simp [phase_ne]

def P (z : Four) := ∏ i, f.unitary (z i)
def T (z : Four) (m : M) := phase (L.ι m) (s z) * P f (r z (L.ι m))
def G (z : Four) := ∑ t, T f z (L.rep t)

theorem P_shift (z : Four) (b : M) :
    P f (fun i => z i + L.ι b) = phase (L.ι b) (∑ i, z i) * P f z := by
  have h : L.χ ε b ^ 4 = 1 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq (L.χ ε b),L.χ_sq,one_pow]
  simp only [P,f.unitary_period,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,h,one_mul]
  simp only [Fin.prod_univ_four,Fin.sum_univ_four,phase_add']

theorem P_single (z : Four) (j : Fin 4) (m : M) :
    P f (z + Pi.single j (L.ι m)) = L.χ ε m * phase (L.ι m) (z j) * P f z := by
  have h (i : Fin 4) : f.unitary (z i + (Pi.single j (L.ι m) : Four) i) =
      (if i = j then L.χ ε m * phase (L.ι m) (z j) else 1) * f.unitary (z i) := by
    by_cases e : i = j
    · subst i; simp [f.unitary_period]
    · simp [e]
  simp only [P,Pi.add_apply,h,Finset.prod_mul_distrib]
  simp

theorem T_period (z : Four) (m b : M) : T f z (m+(b+b)) = T f z m := by
  have e : r z (L.ι (m+(b+b))) = fun i => r z (L.ι m) i + L.ι b := by
    funext i
    simp only [r,map_add,half_add,add_assoc]
    rw [twice_half]
  rw [T,e,P_shift,sum_eq,s_r,T,map_add,map_add,phase_add,phase_add,
    show L.ι m - s z + (L.ι m - s z) = (L.ι m + L.ι m) + -(s z+s z) by abel,
    phase_add',phase_even,phase_neg',phase_add']
  field_simp [phase_ne]

theorem G_single (z : Four) (j : Fin 4) (m : M) :
    G f (z + Pi.single j (L.ι m)) = L.χ ε m * phase (L.ι m) (z j) * G f z := by
  rw [G,← L.sum_shift _ (T_period f _) m,G,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [T,T,map_add,s_single,r_single,P_single]
  rw [show r z (L.ι (L.rep t)) j = z j - s z + half (L.ι (L.rep t)) by rfl]
  linear_combination L.χ ε m * P f (r z (L.ι (L.rep t))) * cross (L.ι (L.rep t)) (L.ι m) (s z) (z j)

end Riemann
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Riemann.G_single
