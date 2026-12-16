module

public import PhysicalAllFixedTagPrintedMoments
public import PhysicalRationalNonunit
import all PhysicalEarlyDeterministicMoments
import all PhysicalPrintedMomentTransfer

@[expose] public section

/-! Astra 6.2. The displayed five own-tag limits on the actual branch that
returns zero when the sampled field prime is nonunit modulo the input. -/
noncomputable section
namespace PhysicalGuardedFixedTagMoments

open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales OriginalMainLocalCount
open MainRoutedSchedule FifthOwnRationalPopulation PhysicalAcceptedMoments MainCommonPrintedBase OriginalFieldLaw
open FiniteExpectation PhysicalJointPrimeMoments PhysicalEarlyDeterministicMoments
open PhysicalAllFixedTagMoments (referenceAt)
open private assemble from PhysicalEarlyDeterministicMoments
open private move from PhysicalPrintedMomentTransfer
open scoped Classical Topology

set_option maxRecDepth 19000
set_option maxHeartbeats 4200000

def terminal {N : ℕ} {Ω : Type*} (Q : Ω→ℕ) (X : Ω→ℝ) (z : Ω) : ℝ :=
  if IsUnit (Q z:ZMod N) then X z else 0

theorem maskSquare {N : ℕ} {Ω : Type*} (J : Law Ω) (Q : Ω→ℕ) (X b : Ω→ℝ)
    (m : ℝ) (cap : ∀z∈J.support,|b z|≤2) :
    J.mean (fun z=>(terminal (N:=N) Q X z/m-b z)^2)≤
      J.mean (fun z=>(X z/m-b z)^2)+4*J.prob (fun z=>¬IsUnit (Q z:ZMod N)) := by
  have bound := J.mono
    (f:=fun z=>(terminal (N:=N) Q X z/m-b z)^2)
    (g:=fun z=>(X z/m-b z)^2+4*(if ¬IsUnit (Q z:ZMod N) then (1:ℝ) else 0)) (by
      intro z hz
      by_cases u : IsUnit (Q z:ZMod N)
      · simp [terminal,u]
      · simp only [terminal,if_neg u,if_pos u,zero_div,zero_sub,neg_sq,mul_one]
        have h := pow_le_pow_left₀ (abs_nonneg (b z)) (cap z hz) 2
        rw [sq_abs,show (2:ℝ)^2=4 by norm_num] at h
        exact h.trans (le_add_of_nonneg_left (sq_nonneg _)))
  rw [J.mean_add,J.mean_scale] at bound
  have e : J.mean (fun z=>if ¬IsUnit (Q z:ZMod N) then (1:ℝ) else 0)=
      J.prob (fun z=>¬IsUnit (Q z:ZMod N)) := by
    unfold Law.prob
    apply J.congr
    intro z _
    by_cases u : IsUnit (Q z:ZMod N) <;> simp [u]
  rwa [e] at bound
theorem badPrime {N M : ℕ} (ep : 0<envSize M) {Ω : Type*} (P : Law Ω) :
    (joint (PhysicalUnmarkedLaw.rational M ep) (fun _=>P)).prob
       (fun z=>¬IsUnit (z.1.1:ZMod N)) =
      originalMean M (fun Q _=>if IsUnit (Q:ZMod N) then 0 else 1) := by
  let F:=fun (Q : ℕ) (_r : ℕ) (_x : Ω)=>if ¬IsUnit (Q:ZMod N) then (1:ℝ) else 0
  let J := joint (PhysicalUnmarkedLaw.rational M ep) (fun _=>P)
  have bridge : J.prob (fun z=>¬IsUnit (z.1.1:ZMod N)) = J.mean (fun z=>F z.1.1 z.1.2 z.2) := by
    unfold Law.prob
    apply J.congr
    intro z _
    by_cases u : IsUnit (z.1.1:ZMod N) <;> simp [F,u]
  calc
    _ = J.mean (fun z=>F z.1.1 z.1.2 z.2) := bridge
    _ = originalMean M (fun Q r=>P.mean (F Q r)) := PhysicalUnmarkedLaw.integrate P M ep F
    _ = _ := ?_
  apply le_antisymm <;> apply originalMono <;> intro Q _ r _
  all_goals
    have eq : P.mean (F Q r)=
        (if IsUnit (Q:ZMod N) then 0 else 1) := by
      by_cases u : IsUnit (Q:ZMod N) <;> simp [F,u,P.mean_const]
    rw [eq]
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n : ℕ) (j : Fin 5) (p : ℕ) (dn : n+2=mainDegree N),Tagged N j p →
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) F)
      (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (mp : 0<envSize (fieldHeight N)),
    let M:=fieldHeight N
    let P:=OriginalFiniteCoefficientLaw.vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    let f:=fieldForm (internal dn mon irr fd base)
    let X:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>
      ((MainRoutedRaw.ordinaryPoints N n j p z.1.1 z.1.2 (f z.1.1 z.1.2) z.2).card:ℝ)
    let v:=referenceAt N j p
    let pass:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>accept (N:=N) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2
    let Z:=terminal (N:=N) (fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>z.1.1) X
    Fits J Z v ε ∧ Fits (conditioned J pass) Z v ε := by
  obtain ⟨d,dp,rad⟩:=PhysicalPrimeMomentTransfer.ratioRadius first second ε firstPos ep
  let h:=min 1 (min d ε/6)
  have hp : 0<h:=lt_min zero_lt_one (div_pos (lt_min dp ep) (by norm_num))
  have hu : h≤1:=min_le_left _ _
  have hh : 6*h≤min d ε:=by linarith only [(min_le_right 1 (min d ε/6) : h≤min d ε/6)]
  have cost:=hh.trans (min_le_right d ε)
  have size:=hh.trans (min_le_left d ε)
  have ratio (a b : ℝ) (ma : |a-first|≤6*h) (mb : |b-second|≤6*h) :=
    rad a b (ma.trans size) (mb.trans size)
  have decay : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  filter_upwards [PhysicalJointPrimeMoments.original rh h hp,PhysicalJointPrimeMoments.guarded rh h hp,
    PhysicalEarlyPrimeLimit.original rh grh (h^2/4) (div_pos (sq_pos_of_pos hp) (by norm_num)),
    PhysicalTopPrimeLimit.original rh grh (h^2/4) (div_pos (sq_pos_of_pos hp) (by norm_num)),
    PhysicalRationalNonunit.original rh 1 zero_lt_one,
    decay.eventually (gt_mem_nhds (show 0<h^2/16 by positivity))]
    with N prime guard early top nonunit small
  intro nz odd rough n j p dn tag F mon irr fd base sp jp mp M P J f X v pass Y
  let b:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>PhysicalSourceRationalCentre.scale M z.1.1
  have prime0:=prime P mp
  obtain ⟨half,bounds,one,two⟩:=guard odd rough dn base sp jp mp
  let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (f Q r) xs).card:ℝ)
  have jointError : 0<v ∧ originalMean M (fun Q r=>DyadicCoefficientDraw.tape
      (ShortScorePhysicalWidth.sigma N) N.size (n+2) (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2))≤h^2/4:=by
    by_cases lower : j.val<3
    · simpa only [v,referenceAt,if_pos lower] using early n j p dn lower tag rough (internal dn mon irr fd base)
    · have upper : route j=0:=by fin_cases j <;> norm_num at lower <;> norm_num [route,Matrix.cons_val_succ]
      obtain ⟨pos,fit⟩:=top n dn rough mon irr fd base j p upper tag
      have eq : v=PhysicalTopPrimeLimit.reference N p:=if_neg lower
      refine ⟨eq ▸ pos,?_⟩
      rw [eq]
      refine (originalMono M _ _ (fun Q hQ r hr=>?_)).trans fit
      dsimp only [Z]
      have e : f Q r=base.form Q r:=MainCommonPrintedBase.same dn mon irr fd base hQ hr
      rw [e]
  have vp:=jointError.1
  have exactSquare : J.mean (fun z=>(X z/v-b z)^2)≤h^2/4:=by
    have identity:=PhysicalUnmarkedLaw.integrate P M mp (fun Q r xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2)
    have per (Q r : ℕ) : P.mean (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2)=
        DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
          (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2):=
      OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
    simp_rw [per] at identity
    exact identity.le.trans jointError.2
  have pbound (z) (hz : z∈J.support) : |b z|≤2:=by
    have bd:=prime0.1 z hz
    exact (abs_of_nonneg bd.1).le.trans bd.2
  have nunit : J.prob (fun z=>¬IsUnit (z.1.1:ZMod N))≤exp (-H N) := by
    rw [badPrime]
    simpa only [one_mul] using nonunit
  have exactGuard : J.mean (fun z=>(Y z/v-b z)^2)≤h^2/2 :=
    (maskSquare J (fun z=>z.1.1) X b v pbound).trans
      (by linarith only [exactSquare,nunit,small])
  have guardedSquare : (conditioned J pass).mean (fun z=>(Y z/v-b z)^2)≤h^2 :=
    (PhysicalPrimeSetupTransfer.square J pass (fun x=>Y x/v) b (h^2/2) half exactGuard).trans_eq (by ring)
  exact ⟨assemble J Y b v ε h vp hp hu cost ratio pbound prime0.2.1 prime0.2.2
      (exactGuard.trans (div_le_self (sq_nonneg _) (by norm_num))),
    assemble (conditioned J pass) Y b v ε h vp hp hu cost ratio bounds one two guardedSquare⟩


theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n : ℕ) (j : Fin 5) (p : ℕ) (dn : n+2=mainDegree N),Tagged N j p →
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) F)
      (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (mp : 0<envSize (fieldHeight N)),
    let M:=fieldHeight N
    let P:=OriginalFiniteCoefficientLaw.vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    let f:=fieldForm (internal dn mon irr fd base)
    let X:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>
      ((MainRoutedRaw.ordinaryPoints N n j p z.1.1 z.1.2 (f z.1.1 z.1.2) z.2).card:ℝ)
    let pass:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>accept (N:=N) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2
    let w:=PhysicalEarlyPrintedReference.normalizer N j p
    let Z:=terminal (N:=N) (fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>z.1.1) X
    0<w ∧ Fits J Z w ε ∧ Fits (conditioned J pass) Z w ε:=by
  let K:=4+|first|+3*|second|
  have kp : 0<K:=by dsimp only [K];linarith only [abs_nonneg first,abs_nonneg second]
  let h:=min 1 (min ε (ε/K))
  have hp : 0<h:=lt_min zero_lt_one (lt_min ep (div_pos ep kp))
  have hu : h≤1:=min_le_left _ _
  have he : h≤ε:=(min_le_right _ _).trans (min_le_left _ _)
  have price : K*h≤ε:=by
    rw [mul_comm K h]
    exact (le_div_iff₀ kp).mp ((min_le_right _ _).trans (min_le_right _ _) : h≤ε/K)
  filter_upwards [original rh grh h hp,
    PhysicalEarlyPrintedReference.band rh (1+h) (by linarith only [hp]),
    PhysicalTopPrintedReference.band rh (1+h) (by linarith only [hp]),
    PhysicalTopPrimeLimit.original rh grh 1 zero_lt_one,
    PhysicalEarlyPrimeLimit.original rh grh 1 zero_lt_one] with N moments bands topBand top positive
  intro nz odd rough n j p dn tag F mon irr fd base sp jp mp M P J f X pass w Z
  let v:=PhysicalAllFixedTagMoments.referenceAt N j p
  have refs : 0<v ∧ v/(1+h)≤w ∧ w≤(1+h)*v:=by
    by_cases lower : j.val<3
    · simp only [v,PhysicalAllFixedTagMoments.referenceAt,if_pos lower]
      exact ⟨(positive n j p dn lower tag rough (internal dn mon irr fd base)).1,bands j p lower⟩
    · have upper : route j=0:=by fin_cases j <;> norm_num at lower <;> norm_num [route,Matrix.cons_val_succ]
      simp only [v,PhysicalAllFixedTagMoments.referenceAt,if_neg lower]
      exact ⟨(top n dn rough mon irr fd base j p upper tag).1,topBand j p upper⟩
  obtain ⟨vp,lo,hi⟩:=refs
  obtain ⟨raw,cond⟩:=moments odd rough n j p dn tag mon irr fd base sp jp mp
  exact ⟨(div_pos vp (by linarith only [hp])).trans_le lo,
    move J Z vp hp hu he price lo hi raw,move (conditioned J pass) Z vp hp hu he price lo hi cond⟩


end PhysicalGuardedFixedTagMoments
#print axioms PhysicalGuardedFixedTagMoments.actual
