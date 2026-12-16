module

public import PhysicalRootCountLaw
public import OriginalMainCountAtPrintedStep

@[expose] public section

/-! Astra 6.2. Exact integral over all original public marks, for functions
of the entire raw tape, including the actual field acceptance branch. -/
noncomputable section
namespace PhysicalMarkedGuardMeasure
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingPublic OriginalFieldLaw PhysicalFiniteSampler OriginalFiniteCoefficientLaw
open OriginalSignedRootTape
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

theorem mass {d : ℕ} (σ j : ℕ) (sp : 0<σ) (jp : 0<j) (R : Set (Fin d→ℤ)) :
    (vectors σ j sp jp d).prob (accepts id R)=finiteMass j σ R := by
  change (vectors σ j sp jp d).mean _=_
  rw [OriginalFiniteCoefficientLaw.original]
  exact congrArg (DyadicCoefficientDraw.tape σ j d) (OriginalMainCountAtPrintedStep.nativeMask R (fun _=>1))

theorem disintegrate {N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    let σ:=ShortScorePhysicalWidth.sigma N
    let E:=fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
    let C:=vectors σ N.size sp ((by decide : 0<64).trans_le large) (n+2)
    FifthIncomingPublic.markedMean (originalSampler N large sp) M f F=originalMean M
      (fun Q r=>∑s : ZMod q,if admissible q Q r s then
        finiteMass N.size σ (E Q r s)*(conditioned C (accepts id (E Q r s))).mean (F Q r s) else 0) := by
  intro σ E C
  let u:=originalSampler N large sp
  have point (Q r : ℕ) (s : ZMod q) :
      SamplerTransfer.vector u.mean (n+2) (fun xs=>if FifthIncomingPublic.marked Q r (f Q r) s xs then F Q r s xs else 0)=
      if admissible q Q r s then finiteMass N.size σ (E Q r s)*(conditioned C (accepts id (E Q r s))).mean (F Q r s) else 0 := by
    by_cases hs : admissible q Q r s
    · rw [if_pos hs,←mass σ N.size sp ((by decide : 0<64).trans_le large),conditionalIntegral,OriginalFiniteCoefficientLaw.original,←originalSamplerTape N large sp]
      apply FifthIncomingDebit.vectorLength
      intro xs len
      exact if_congr (FifthIncomingDebit.markSupport (f Q r) s hs len) rfl rfl
    · have none (xs : List (Option ℤ)) : ¬FifthIncomingPublic.marked Q r (f Q r) s xs:=fun h=>hs h.1
      simp only [none,hs,if_false,FifthWindowCase.vectorConst]
  unfold FifthIncomingPublic.markedMean
  simp_rw [vectorSum]
  apply congrArg (originalMean M)
  funext Q r
  exact sum_congr rfl (fun s _=>point Q r s)

theorem smallLoss {N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (A : ℕ→ℕ→List (Option ℤ)→Prop) (δ : ℝ) (δ0 : 0≤δ)
    (ep : 0<envSize M) (S : ℕ→Prop)
    (bad : originalMean M (fun Q _=>if S Q then (0:ℝ) else 1)≤δ) :
    let σ:=ShortScorePhysicalWidth.sigma N
    let E:=fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
    let C:=vectors σ N.size sp ((by decide : 0<64).trans_le large) (n+2)
    (∀Q∈fieldPrimes M,∀r∈offsets M,∀s,admissible q Q r s →
      (q:ℝ)*finiteMass N.size σ (E Q r s)≤3 ∧
      (S Q → 1-(conditioned C (accepts id (E Q r s))).prob (A Q r)≤δ)) →
    FifthIncomingPublic.markedMean (originalSampler N large sp) M f (fun Q r (_ : ZMod q) xs=>if A Q r xs then 0 else 1)≤6*δ := by
  intro σ E C cap
  let b:=fun Q↦if S Q then (0:ℝ) else 1
  have qp : (0:ℝ)<q:=Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  rw [disintegrate]
  have bound:=originalMono M _ (fun Q _=>3*(b Q+δ)) (fun Q hQ r hr=>by
    have each (s : ZMod q) :
        (if admissible q Q r s then finiteMass N.size σ (E Q r s)*
          (conditioned C (accepts id (E Q r s))).mean (fun xs=>if A Q r xs then 0 else 1) else 0)≤
        (3/q)*(b Q+δ) := by
      have bn : 0≤b Q:=by dsimp only [b];split <;> norm_num
      have bp:=add_nonneg bn δ0
      split
      · rename_i hs
        have data:=cap Q hQ r hr s hs
        let p:=conditioned C (accepts id (E Q r s))
        let loss:=p.prob (fun xs=>¬A Q r xs)
        have l0 : 0≤loss:=p.mean_nonneg (fun _ _=>by split <;> norm_num)
        have comp:=AcceptedCountTransfer.complement p (A Q r)
        have l1 : loss≤1:=(p.mono (g:=fun _=>1) (fun _ _=>by split <;> norm_num)).trans_eq (p.mean_const 1)
        have price : loss≤b Q+δ:=by
          by_cases h : S Q
          · simpa only [b,if_pos h,zero_add] using (show loss≤δ by linarith only [data.2 h,comp])
          · simpa only [b,if_neg h] using l1.trans (le_add_of_nonneg_right δ0)
        have convert : p.mean (fun xs=>if A Q r xs then 0 else 1)=loss := by
          apply p.congr
          intro xs _
          by_cases h : A Q r xs <;> simp [h]
        rw [convert]
        exact mul_le_mul ((le_div_iff₀ qp).mpr ((mul_comm _ _).le.trans data.1)) price l0 (div_nonneg (by norm_num) qp.le)
      · exact mul_nonneg (div_nonneg (by norm_num) qp.le) bp
    have h:=sum_le_sum (fun s (_ : s∈(univ : Finset (ZMod q)))=>each s)
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
    exact h.trans_eq (by field_simp))
  have add : originalMean M (fun Q _=>b Q+δ)=originalMean M (fun Q _=>b Q)+δ := by
    calc _ = originalMean M (fun Q _=>b Q)+originalMean M (fun _ _=>δ) := by simp only [originalMean,sum_add_distrib,add_div]
         _ = _ := by rw [FifthOwnRationalPopulation.meanConst M ep δ]
  rw [originalScale,add] at bound
  linarith only [bound,bad]

end PhysicalMarkedGuardMeasure
#print axioms PhysicalMarkedGuardMeasure.smallLoss
