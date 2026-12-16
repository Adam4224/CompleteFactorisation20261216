module

public import ExactClassProposalBounds

@[expose] public section

/-! Astra 6.2. Primitive fair-bit mass for each reduced class from
the literal bounded outer sampler, with the common retry cost paid. -/
noncomputable section
namespace BoundedClassDraw
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiClassLaw KalaiOuterAcceptance KalaiDyadicProposal
open ClassSamplerPrecision ExactClassProposalBounds Filter
open scoped BigOperators Classical Topology

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤scale N → ∀r R : ℕ, 2≤r → 1≤R → 2*R*(19+4*scale N)≤2^r →
      let K:=scale N
      let L:=PhysicalRectangleRatio.limits K r (count K r)
      ∃q,fits q (KalaiBinaryClassCursor.accepted rh grh N L) ∧
        ∀x : Reduced N, (1-((19:ℝ)+4*K)*eps r)/(Fintype.card (Reduced N):ℝ)≤q.mean (hit x) := by
  filter_upwards [eventually_acceptance_poly rh grh, Filter.eventually_ge_atTop (1:ℕ)] with N chance pos
  intro odd large r R acc many precision
  let K:=scale N
  let n:=count K r
  obtain ⟨p,agree,all⟩:=ExactClassProposalBounds.native rh grh N r n large acc
  refine ⟨FairFiniteRetry.retry p n,FairFiniteRetry.native agree n,fun x=>?_⟩
  let b:=p.mean FairFiniteRetry.miss
  let S:ℝ:=Fintype.card (Reduced N)
  let P:=ideal K
  let low:=lower K r
  let hi:=upper r
  letI : Nonempty (Reduced N):=nonempty_reduced pos
  have spos : 0<S := Nat.cast_pos.mpr Fintype.card_pos
  have positive:=ClassSamplerPrecision.relative (K:=K) acc
  have hp : 0<hi := zero_lt_one.trans_le positive.2.1
  have mass:=FairFiniteRetry.ranges p
  have rate : low*S*P≤1-b ∧ 1-b≤hi*S*P := by
    rw [show 1-b=p.mean live by dsimp [b];linarith only [mass.2.2],ExactClassProposalBounds.total]
    have l:=Finset.sum_le_sum fun (i : Reduced N) (_ : i∈Finset.univ)=>(all i).1
    have u:=Finset.sum_le_sum fun (i : Reduced N) (_ : i∈Finset.univ)=>(all i).2
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at l u
    change low*S*P≤_ ∧ _≤hi*S*P
    have el : low*S*P=S*(low*P) := by ring
    have eu : S*(hi*P)=hi*S*P := by ring
    exact ⟨el.le.trans l,u.trans eu.le⟩
  have supply : 1/(448*((K:ℝ)+1)^3)≤S*P := by
    have z:=chance odd
    rw [proposal_success _ (KalaiRootBound.class_root_bound N)] at z
    simpa only [S,P,ideal,K,mul_one_div] using z
  have half:=ClassSamplerPrecision.half many acc precision
  have speed : 1/(896*((K:ℝ)+1)^3)≤1-b := by
    have m:=mul_le_mul half supply (by positivity) positive.1.le
    have eq : 1/(896*((K:ℝ)+1)^3)=(1/2:ℝ)*(1/(448*((K:ℝ)+1)^3)) := by
      field_simp [show (K:ℝ)+1≠0 by positivity] <;> ring
    rw [eq];exact m.trans ((mul_assoc _ _ _).symm.le.trans rate.1)
  have bound:=FairFiniteRetry.normalize (P:=P) (S:=S) positive.1 hp spos (all x) rate mass.1 (enough (r:=r) b speed mass.1)
  rw [FairFiniteRetry.exact_rate p n _ (by simp [hit])]
  refine le_trans ?_ bound.1
  have ep:=ClassSamplerPrecision.range acc
  have ler : 1-eps r≤1 := sub_le_self _ ep.1
  have ge : 0≤1-eps r := by linarith only [ep.2]
  have kpos : 0≤((18:ℝ)+4*K)*eps r := mul_nonneg (by positivity) ep.1
  have cut:=product_loss (low/hi) (1-eps r) (((18:ℝ)+4*K)*eps r) (eps r) ler positive.2.2 le_rfl ge kpos
  have finish : 1-((19:ℝ)+4*K)*eps r≤(1-eps r)*(low/hi) := by
    calc _ = 1-(((18:ℝ)+4*K)*eps r+eps r) := by ring
         _ ≤ _ := cut.trans_eq (mul_comm _ _)
  exact (div_le_div_of_nonneg_right finish spos.le).trans_eq (by dsimp only [low]; field_simp [spos.ne',hp.ne'])

end BoundedClassDraw
set_option linter.hashCommand false in
#print axioms BoundedClassDraw.original
