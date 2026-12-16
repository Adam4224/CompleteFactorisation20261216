module

public import PhysicalLateAuxiliaryProxyTail

@[expose] public section

/-! Astra 6.2. The one-twentieth event for a count decomposed on a single tape. -/
noncomputable section
namespace PhysicalLateCountArithmetic
open Filter Real Finset IntegerInputScales
open PhysicalLateAuxiliaryProxyTail (fail)
open scoped Classical Topology
def exceeds (v x : ℝ) : ℝ:=if v < |x| then 1 else 0

theorem threshold {Z U S T m b : ℝ} (mp : 0<m) (b2 : b≤2) (eq : Z=U+T) :
    exceeds (m/20) (Z-m*b)≤exceeds (1/100) (S/m-b)+fail S U+65536*(T/m)^2:=by
  have nonneg (v x : ℝ) : 0≤exceeds v x:=by unfold exceeds;split <;> norm_num
  have f0 : 0≤fail S U:=by unfold fail;split <;> norm_num
  have e1 : exceeds (m/20) (Z-m*b)≤1:=by unfold exceeds;split <;> norm_num
  have z0:=mul_nonneg (by norm_num : (0:ℝ)≤65536) (sq_nonneg (T/m))
  by_cases a : 1/100 < |S/m-b|
  · rw [show exceeds (1/100) (S/m-b)=1 from if_pos a]
    linarith only [e1,f0,z0]
  by_cases c : S/64 < |U-S|
  · rw [show fail S U=1 from if_pos c]
    linarith only [e1,nonneg (1/100) (S/m-b),z0]
  have ap:=le_of_not_gt a
  have cp:=le_of_not_gt c
  by_cases t : 1/256 < |T/m|
  · have sr:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/256) t.le 2
    rw [sq_abs] at sr
    linarith only [sr,e1,f0,nonneg (1/100) (S/m-b)]
  · have sc : S/m≤2+1/100:=by linarith only [b2,ap,le_abs_self (S/m-b)]
    have cu : |(U-S)/m|≤(2+1/100)/64:=by
      rw [abs_div,abs_of_pos mp]
      exact (div_le_div_of_nonneg_right cp mp.le).trans
        ((by ring : S/64/m=(S/m)/64).le.trans (div_le_div_of_nonneg_right sc (by norm_num)))
    have obs : Z-m*b=m*((S/m-b)+(U-S)/m+T/m):=by rw [eq];field_simp [mp.ne'];ring
    have sub : |Z-m*b|≤m/20:=by
      rw [obs,abs_mul,abs_of_pos mp,div_eq_mul_inv m]
      apply mul_le_mul_of_nonneg_left _ mp.le
      have w:=abs_add_le ((S/m-b)+(U-S)/m) (T/m)
      have v:=abs_add_le (S/m-b) ((U-S)/m)
      linarith only [w,v,ap,cu,le_of_not_gt t]
    rw [show exceeds (m/20) (Z-m*b)=0 from if_neg (not_lt.mpr sub)]
    linarith only [f0,z0,nonneg (1/100) (S/m-b)]

theorem energy {Z U S T m b : ℝ} (eq : Z=U+T) :
    (Z/m-b)^2≤3*((U/m-S/m)^2+(T/m)^2+(S/m-b)^2):=by
  rw [eq,add_div]
  nlinarith only [sq_nonneg ((U/m-S/m)-T/m),sq_nonneg (T/m-(S/m-b)),sq_nonneg ((S/m-b)-(U/m-S/m))]

theorem price : ∀ᶠ N : ℕ in atTop,(65540:ℝ)*(D N)^(-7*B N)≤(D N)^(-6*B N):=by
  filter_upwards [Dtop.eventually_ge_atTop 65540] with N h
  have d1 : 1≤D N:=(by norm_num : (1:ℝ)≤65540).trans h
  have dp:=zero_lt_one.trans_le d1
  have b : (10:ℝ)^3≤B N:=pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (Nat.cast_nonneg _)) 3
  calc _ ≤ D N*(D N)^(-7*B N):=mul_le_mul_of_nonneg_right h (rpow_nonneg dp.le _)
       _ = (D N)^(1+-7*B N):=by
         conv_lhs =>
           arg 1
           rw [←rpow_one (D N)]
         exact (rpow_add dp _ _).symm
       _ ≤ _:=rpow_le_rpow_of_exponent_le d1 (by linarith only [b])
end PhysicalLateCountArithmetic
#print axioms PhysicalLateCountArithmetic.threshold
#print axioms PhysicalLateCountArithmetic.energy
#print axioms PhysicalLateCountArithmetic.price
