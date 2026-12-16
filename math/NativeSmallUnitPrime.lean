module

public import NativePrimeCharacterBound
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. A nonprincipal character has a nontrivial unit prime
value at a fixed polynomial in the modulus bit length. -/
noncomputable section
namespace NativeSmallUnitPrime
open Finset Filter Real CharacterPhases PrivateSplitSupply NativePrimeCharacterBound ImprimitiveEuler
open scoped Classical Topology BigOperators
set_option maxHeartbeats 1200000

def cap (K m : ℕ) := K*(m.size+1)^5

theorem log_size {m : ℕ} (mp : 0<m) : Real.log m ≤ m.size := by
  have h : (m:ℝ) ≤ (2:ℝ)^m.size := by exact_mod_cast (Nat.lt_size_self m).le
  have l := Real.log_le_log (Nat.cast_pos.mpr mp) h
  rw [Real.log_pow] at l
  exact l.trans (by nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    show (0:ℝ)≤m.size by positivity])

theorem size_to_cap {K m : ℕ} (kp : 0<K) :
    ((m.size+1:ℕ):ℝ) ≤ (cap K m:ℝ)^(1/5:ℝ) := by
  have a : ((m.size+1:ℕ):ℝ)^5 ≤ (cap K m:ℝ) := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.zero_le ((m.size+1)^5)) (show 1≤K by omega))
  have b := Real.rpow_le_rpow (by positivity) a (by norm_num : (0:ℝ)≤1/5)
  rwa [←Real.rpow_natCast,←Real.rpow_mul (by positivity : (0:ℝ)≤((m.size+1:ℕ):ℝ)),
    show ((5:ℕ):ℝ)*(1/5:ℝ)=1 by norm_num,Real.rpow_one] at b

def PrefixEstimates (D : ℝ) : Prop :=
  ∀ x : ℕ,2≤x →
  |logMass (allPrimes x)-(x:ℝ)| ≤ D*tauBound x ∧
  ∀ m,0<m → ∀ ψ : Character m,ψ≠1 → DirichletCharacter.IsPrimitive ψ →
    |∑ p∈allPrimes x,(ψ p).re*Real.log p| ≤ D*EulerCutoff.size m 0*tauBound x

def SeparatingPrime (K : ℕ) : Prop :=
  ∀ m,0<m → ∀ χ : Character m,χ≠1 →
    ∃ p, p.Prime ∧ p≤cap K m ∧ ¬p∣m ∧ χ p≠1

theorem next_at (D : ℝ) (dz : 0≤D) (u : PrefixEstimates D) (K : ℕ) (k2 : 2≤K)
    (hK : ∀ x : ℕ,K≤x → 2*(5*D+2)*(x:ℝ)^(4/5:ℝ)≤x) : SeparatingPrime K := by
  intro m mp χ non
  by_contra! absent
  let x := cap K m
  have kin : K≤x := by
    dsimp only [x,cap]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have x2 : 2≤x := k2.trans kin
  have xp : 0<(x:ℝ) := Nat.cast_pos.mpr (by omega)
  have x1 : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
  let w : ℝ := (x:ℝ)^(1/5:ℝ)
  let v : ℝ := (x:ℝ)^(4/5:ℝ)
  have w1 : 1≤w := Real.one_le_rpow x1 (by norm_num)
  have small : (m.size:ℝ)+1≤w := by
    have z := size_to_cap (m:=m) (show 0<K by omega)
    simpa only [Nat.cast_add,Nat.cast_one] using z
  have logm : Real.log m≤w := (log_size mp).trans (by linarith only [small])
  have mulwv : w*tauBound x=v := by
    dsimp only [w,v,tauBound]
    rw [←Real.rpow_add xp];norm_num
  have wv : w≤v := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have height : EulerCutoff.size m 0≤4*w := by
    unfold EulerCutoff.size
    rw [abs_zero,add_zero,Real.log_mul (Nat.cast_ne_zero.mpr mp.ne') (by norm_num)]
    linarith only [logm,w1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lift := primitiveLift χ mp non
  have primitiveHeight : EulerCutoff.size χ.conductor 0≤EulerCutoff.size m 0 := by
    simp only [EulerCutoff.size,abs_zero,add_zero]
    apply add_le_add_right
    apply Real.log_le_log (by have : (0:ℝ)<χ.conductor := Nat.cast_pos.mpr lift.1;positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lift.2.1) (by norm_num)
  have forced := interference mp χ non
    (fun p hp dv => absent p (mem_filter.mp hp).2 (mem_Icc.mp (mem_filter.mp hp).1).2 dv)
  have estimates := u x x2
  have t := (abs_le.mp (estimates.2 _ lift.1 _ lift.2.2.1 lift.2.2.2.1)).2
  have ident : (x:ℝ)≤D*tauBound x+D*EulerCutoff.size χ.conductor 0*tauBound x+2*Real.log m := by
    linarith only [forced,(abs_le.mp estimates.1).1,t]
  have j : D*EulerCutoff.size χ.conductor 0*tauBound x≤4*D*v := by
    have z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (primitiveHeight.trans height) dz)
      (show 0≤tauBound x by dsimp only [tauBound];positivity)
    calc
      _ ≤ D*(4*w)*tauBound x := z
      _ = 4*D*v := by rw [←mulwv];ring
  have k : D*tauBound x≤D*v := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (3/5:ℝ)≤4/5)) dz
  have big : 2*(5*D+2)*v≤(x:ℝ) := hK x kin
  linarith only [xp,logm,wv,ident,j,k,big]

theorem next_unit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ K : ℕ,0<K ∧ SeparatingPrime K := by
  obtain ⟨D,dz,u⟩ := primeSums rh grh
  have ev := TiltedLimits.powers (2*(5*D+2)) (4/5) 1 (by norm_num)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (lim.eventually ev)
  refine ⟨max K 2,by omega,next_at D dz u _ (le_max_right K 2) ?_⟩
  intro x hx
  simpa only [Real.rpow_one] using hK x ((le_max_left K 2).trans hx)

end NativeSmallUnitPrime
