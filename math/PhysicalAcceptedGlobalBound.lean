module

public import PhysicalMarkedGuardMeasure

@[expose] public section

/-! Astra 6.2. Keeping an event of large mass when a count has a relative
second-moment bound. The mark and the event can depend on the same tape. -/
noncomputable section
namespace PhysicalAcceptedGlobalBound
open Real FifthWindowCase FifthIncomingPublic
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

private theorem young (z t : ℝ) (tp : 0<t) : z≤(1/(4*t))*z^2+t := by
  apply (mul_le_mul_iff_left₀ (show 0<4*t by positivity)).mp
  have eq : (1/(4*t)*z^2+t)*(4*t)=z^2+4*t^2:=by field_simp
  rw [eq]
  nlinarith only [sq_nonneg (z-2*t)]

theorem restrict {d q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form d)
    (A : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) (Z : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    {C : ℝ} (cp : 0<C) :
    let ν:=markedMean u M f (q:=q)
    let m:=ν (fun _ _ _ _=>1)
    let a:=ν (fun Q r s xs=>if A Q r s xs then 1 else 0)
    let l:=ν (fun Q r s xs=>if A Q r s xs then 0 else 1)
    let μ:=ν Z/m
    let S:=ν (fun Q r s xs=>(Z Q r s xs)^2)
    let x:=ν (fun Q r s xs=>if A Q r s xs then Z Q r s xs else 0)
    let T:=ν (fun Q r s xs=>if A Q r s xs then (Z Q r s xs)^2 else 0)
    0<m → 0<a → a≤m → 0<μ → S/m/μ^2≤C → l/m≤1/(4*C) →
      ν Z/2≤x ∧ 0<x/a ∧ T/a/(x/a)^2≤4*C := by
  intro ν m a l μ S x T mp ap am mup second loss
  let t:=C*μ
  have tp : 0<t:=mul_pos cp mup
  let Zb:=fun Q r s xs=>if A Q r s xs then 0 else Z Q r s xs
  have debit:=orderedOnMarks u M f Zb
    (fun Q r s xs=>(1/(4*t))*(Z Q r s xs)^2+t*(if A Q r s xs then 0 else 1))
    (fun Q _ r _ s xs _=>by
      by_cases h : A Q r s xs
      · simp only [Zb,if_pos h,mul_zero,add_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      · simpa only [Zb,if_neg h,mul_one] using young (Z Q r s xs) t tp)
  rw [addOnMarks,scaleOnMarks,scaleOnMarks] at debit
  change ν Zb≤(1/(4*t))*S+t*l at debit
  have sU : S≤C*μ^2*m:=(div_le_iff₀ mp).mp ((div_le_iff₀ (sq_pos_of_pos mup)).mp second)
  have lU : l≤(1/(4*C))*m:=(div_le_iff₀ mp).mp loss
  have sum : x+ν Zb=ν Z:=by
    rw [←addOnMarks]
    congr 1
    funext Q r s xs
    by_cases h : A Q r s xs <;> simp [h,Zb]
  have muEq : μ*m=ν Z:=div_mul_cancel₀ _ mp.ne'
  have budget : (1/(4*t))*S+t*l≤μ*m/2 := calc
    _ ≤ (1/(4*t))*(C*μ^2*m)+t*((1/(4*C))*m):=add_le_add
      (mul_le_mul_of_nonneg_left sU (by positivity)) (mul_le_mul_of_nonneg_left lU tp.le)
    _ = _:=by dsimp only [t];field_simp [cp.ne',mup.ne'];ring
  have lower : ν Z/2≤x:=by linarith only [sum,debit,budget,muEq]
  have xp : 0<x:=(half_pos ((mul_pos mup mp).trans_eq muEq)).trans_le lower
  have subset : T≤S:=orderedOnMarks u M f _ _ (fun Q _ r _ s xs _=>by
    by_cases h : A Q r s xs
    · simp only [h,if_true,le_refl]
    · simp only [h,if_false];exact sq_nonneg _)
  have zp : 0<ν Z:=(mul_pos mup mp).trans_eq muEq
  have hsq:=(pow_le_pow_left₀ (div_nonneg zp.le (by norm_num)) lower 2)
  have numer : T*a≤4*C*x^2:=calc
    _ ≤ (C*μ^2*m)*a:=mul_le_mul_of_nonneg_right (subset.trans sU) ap.le
    _ ≤ (C*μ^2*m)*m:=mul_le_mul_of_nonneg_left am (mul_nonneg (mul_nonneg cp.le (sq_nonneg _)) mp.le)
    _ = 4*C*(ν Z/2)^2:=by rw [←muEq];ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hsq (by positivity)
  refine ⟨lower,div_pos xp ap,?_⟩
  calc T/a/(x/a)^2=T*a/x^2:=by field_simp [ap.ne',xp.ne']
       _ ≤ 4*C:=(div_le_iff₀ (sq_pos_of_pos xp)).mpr numer

end PhysicalAcceptedGlobalBound
#print axioms PhysicalAcceptedGlobalBound.restrict
