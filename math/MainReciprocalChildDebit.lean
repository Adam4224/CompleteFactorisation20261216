module

public import MainParentChildIncidences
public import MainSharedFieldSelection
public import MainOriginalCountMixture
public import MainNativeBandCalibration

@[expose] public section

/-! Astra 6.2. In the actual recursive main boxes, an arbitrary bad-child
event on the same sampled field costs its original marked mass times a
polynomial divided by q, plus a negligible additive reciprocal-prime cost. -/
noncomputable section
namespace MainReciprocalChildDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic MainSelectedBand MainNativeBandCalibration
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

abbrev coeff (N e : ℕ) (θ : ℝ) (p : ℕ) : ℝ := 1/((p:ℝ)*ownReference N e p θ)

def incoming {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (J : Finset ℕ) (keep : ℕ→PointMask q) :
    MarkFunction q ℝ := fun Q r s xs=>∑k∈J,
      MainParentChildIncidences.count (e:=e) N θ A (2^k) (coeff N e θ) (keep k) Q r s xs

private theorem band {n e q : ℕ} [Fact q.Prime] (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (k : ℕ)
    (hk : k∈valid N e θ) (keep : PointMask q) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
    MainParentChildIncidences.count (e:=e) N θ A (2^k) (coeff N e θ) keep Q r s xs ≤
    weight N e θ k*selected N θ A (mode N e θ k).ask keep Q r s xs := by
  let lo := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (mem_Ico.mp hk).1
  have hi : 2*2^k≤2^e := by rw [mul_comm,←pow_succ];exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).2
  have one := MainParentChildIncidences.bounded (q:=q) zero_lt_one N θ A (2^k) (fun _=>1) lo hi
    (fun _ _=>⟨le_rfl,le_rfl⟩) keep Q r s xs
  rw [mode,dif_pos hk]
  apply le_trans _ (mul_le_mul_of_nonneg_left one (weightNonneg N e θ k))
  unfold MainParentChildIncidences.count
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (weightDominates N e θ k p hp) (Nat.cast_nonneg _)

private theorem massNonneg {n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form n)
    (bad : MarkFunction q Prop) :
    0≤markedMean u M f (fun Q r s xs => if bad Q r s xs then 1 else 0) := by
  have z := scaleOnMarks u M f 0 (fun _ _ (_ : ZMod q) _ => (1:ℝ))
  simp only [zero_mul] at z
  apply z.symm.le.trans
  apply orderedOnMarks
  intro Q _ r _ s xs _
  split <;> norm_num

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    q≤2^next N e θ → ∀J : Finset ℕ,J⊆valid N e θ →
    ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u := originalSampler N large sp
    let f := fieldForm A
    ∀(bad : MarkFunction q Prop) (keep : ℕ→PointMask q),
    let I := incoming (e:=e) N θ A J keep
    let mass := markedMean u (M N) f (fun Q r s xs => if bad Q r s xs then 1 else 0)
    let P := (D N)^(134:ℝ)/(q:ℝ)
    markedMean u (M N) f (fun Q r s xs => if bad Q r s xs then I Q r s xs else 0) ≤
       ((D N)^(17001:ℝ)*mass+8*(D N)^(-(7/2:ℝ)*B N))*P ∧
    markedMean u (M N) f (fun Q r s xs => (max (I Q r s xs-(D N)^(17001:ℝ)*P) 0)^2) ≤
       5*(D N)^(-7*B N)*P^2 := by
  filter_upwards [MainSharedFieldSelection.pooled (ι:=ℕ) rh grh 1 zero_lt_one,
    MainOriginalCountMixture.original rh grh 1 zero_lt_one,MainNativeBandCalibration.budget rh grh,
    printedStep,IntegerInputScales.geometry] with N select tail prices steps geo
  intro n e q deg elo ehi pr qlo rough θ qY J subJ A large sp u f bad keep I mass P
  letI : Fact q.Prime := ⟨pr⟩
  let a := weight N e θ
  let o := mode N e θ
  let V := internalWidth N e
  let T := fun k=>population N e q*envelope N q V (o k).ask
  let T₀ := ∑k∈J,a k*T k
  let K := (D N)^(17001:ℝ)
  let δ := (D N)^(-(7/2:ℝ)*B N)
  have qhi := qY.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (steps e elo ehi).2.2.1)
  have dp : 0<D N := zero_lt_one.trans_le geo.1
  have kp : 0≤K := (rpow_pos_of_pos dp _).le
  have d0 : 0≤δ := (rpow_pos_of_pos dp _).le
  have m0 : 0≤mass := massNonneg u f bad
  have az : ∀j∈J,0≤a j := fun j _=>weightNonneg N e θ j
  have budget : T₀≤P := prices e q elo ehi pr qlo qY sp J subJ
  have cover (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
      I Q r s xs≤∑k∈J,a k*selected N θ A (o k).ask (keep k) Q r s xs :=
    sum_le_sum (fun j hj=>band N θ A j (subJ hj) (keep j) Q r s xs)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left budget (add_nonneg (mul_nonneg kp m0) (mul_nonneg (by norm_num) d0)))
    apply le_trans _ (select n e q deg elo ehi pr qlo qhi rough J o a az A large sp bad keep)
    apply orderedOnMarks
    intro Q _ r _ s xs _
    by_cases h : bad Q r s xs
    · simp only [if_pos h]
      exact cover Q r s xs
    · simp only [if_neg h,mul_zero,sum_const_zero,le_refl]
  · have tail' := tail n e q deg elo ehi pr qlo qhi rough A large sp J o a az I (by
      intro Q _ r _ s xs _
      apply (cover Q r s xs).trans
      exact sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left
        (subcount N θ A (o j).ask (keep j) Q r s xs) (az j hj)))
    have pop0 : 0≤population N e q := by
      unfold population childReference
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have Tpos : 0≤T₀ := sum_nonneg (fun k hk=>mul_nonneg (az k hk)
      (mul_nonneg pop0
      ((exp_pos _).le.trans (floorEnvelope N q V (o k).ask))))
    apply le_trans _ (tail'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Tpos budget 2)
      (mul_nonneg (by norm_num) (rpow_pos_of_pos dp _).le)))
    apply orderedOnMarks
    intro Q _ r _ s xs _
    apply pow_le_pow_left₀ (le_max_right _ _) _ 2
    apply max_le_max_right
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left budget kp) _

end MainReciprocalChildDebit
#print axioms MainReciprocalChildDebit.original
