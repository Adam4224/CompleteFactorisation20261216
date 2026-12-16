module

public import FifthIncomingAllPrimes
public import FifthActiveChildLaw

@[expose] public section

/-! Astra 6.2. Original-law debit of all active first-child ordinary failures. -/
noncomputable section
namespace FifthActiveDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization FifthIncomingDebit FifthActiveRational FifthIncomingAllPrimes
open FifthIncomingClosed (price rateFactor)
open scoped Classical BigOperators Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

private theorem rationalUnion {C : ℝ} {N q : ℕ} [Fact q.Prime]
    (badCount : badProbability q (y N) (M N) (childV N)≤exp (-FifthOwnRationalPopulation.workScale N/2000000))
    (badGrid : FifthChildRationalGrid.markedMean q (M N)
      (fun Q r s => if FifthChildRationalGrid.gridBad C N q Q r s then 1 else 0)≤exp (-FifthOwnRationalPopulation.workScale N/4000000)) :
    FifthChildRationalGrid.markedMean q (M N) (fun Q r s => if rationalBad C N q Q r s then 1 else 0)≤
      exp (-FifthOwnRationalPopulation.workScale N/2000000)+exp (-FifthOwnRationalPopulation.workScale N/4000000) := by
  let R (Q r : ℕ) (s : ZMod q) : ℝ := if FifthChildRationalPopulation.IsDeficient N q Q r s then 1 else 0
  let G (Q r : ℕ) (s : ZMod q) : ℝ := if FifthChildRationalGrid.gridBad C N q Q r s then 1 else 0
  have equal : FifthChildRationalGrid.markedMean q (M N) R=badProbability q (y N) (M N) (childV N) := by
    unfold FifthChildRationalGrid.markedMean badProbability FifthIncoming.badCount
    congr 1
    congr 1
    funext Q r
    rw [←sum_filter,←sum_filter]
    have eq : (univ.filter (admissible q Q r)).filter (FifthChildRationalPopulation.IsDeficient N q Q r)=
      (univ : Finset (ZMod q)).filter (deficient q (y N) (M N) (childV N) Q r) := by
      ext s
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
    rw [eq]
    simp only [sum_const,nsmul_eq_mul,mul_one]
  have cmp := FifthChildRationalGrid.markedMono q (M N)
    (fun Q r s => if rationalBad C N q Q r s then 1 else 0) (fun Q r s => R Q r s+G Q r s)
    (by
      intro Q _ r _ s _
      by_cases hr : FifthChildRationalPopulation.IsDeficient N q Q r s <;>
        by_cases hg : FifthChildRationalGrid.gridBad C N q Q r s <;> simp [rationalBad,R,G,hr,hg])
  rw [FifthChildRationalGrid.markedAdd] at cmp
  exact cmp.trans (add_le_add (equal.trans_le badCount) badGrid)

theorem activeMarks (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀q : Active N,∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
        (by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
            exact markedMean (originalSampler N large sp) (M N) base.form
              (fun Q r s xs => if FifthIncomingRough.bad C N n q.val base.form Q r s xs then 1 else 0)≤price N) := by
  obtain ⟨G,G0,child⟩ := FifthActiveChildLaw.originalOwnLaw rh grh 1 (by norm_num)
  refine ⟨G,G0,?_⟩
  filter_upwards [child,activeIncoming,incomingRootGuard,FifthChildRootLaw.conditional,FifthOwnSource.prices]
    with N child mapped guard root own
  intro n degree rough q F monic irr fd base large sp
  letI : Fact q.val.Prime := ⟨(activeData q).1⟩
  obtain ⟨_,_,qy⟩ := activeData q
  let qa : Incoming N := ⟨q.val,mapped q⟩
  obtain ⟨q2,wide,small⟩ := guard qa
  obtain ⟨env,defic,grid,bound⟩ := child q
  have allow (p : ℕ) (pp : p.Prime) (hp : p≤y N) : ¬p∣N := rough p pp (hp.trans own.2.1)
  have h := integrate (N:=N) (n:=n) (q:=q.val) (Hf:=M N) large sp q2 wide small env base.form
    (rationalBad G N q.val) (FifthIncomingRough.childOutside N n q.val base.form) (exp (-(60*ShortDescent.rate N))) (exp_pos _).le
    (fun Q _ r _ s hs => (root n Q r q.val degree q2 qy (base.form Q r) s hs).1)
    (by
      intro Q hQ r hr s hs good
      have noDef : ¬FifthChildRationalPopulation.IsDeficient N q.val Q r s := fun p => good (Or.inl p)
      have noGrid : ¬FifthChildRationalGrid.gridBad G N q.val Q r s := fun p => good (Or.inr p)
      obtain ⟨anchor,digits,bits,original,binary⟩ := base.valid Q hQ r hr
      have anchor' : FifthBaseCenter.homogeneous (base.c Q r) (mainDegree N) (r:ℤ) (Q:ℤ)=N := by rw [←degree]; exact anchor
      have digits' (j : ℕ) (jp : 0<j) (jd : j≤mainDegree N) : |(base.c Q r j:ℝ)|≤(Q:ℝ)/2 := digits j jp (degree.symm ▸ jd)
      have bcase : baseForm 2 (base.form Q r)=F := binary
      have i : Irreducible (baseForm 2 (base.form Q r)) := bcase.symm ▸ irr
      have m : (baseForm 2 (base.form Q r)).Monic := bcase.symm ▸ monic
      have d : (baseForm 2 (base.form Q r)).natDegree=n+2 := bcase.symm ▸ fd
      have a := bound n Q r (base.c Q r) (base.e Q r) degree hQ hr allow anchor' digits' bits original i m d s hs noDef noGrid
      have cert := a.2.2.2.2
      have field : ShortScorePhysicalWidth.fieldM N=M N := rfl
      rw [field] at cert
      unfold FifthIncomingRough.childOutside
      simp only [BaseFamily.form,FifthChildRationalPopulation.Cutoff,y] at cert ⊢
      convert cert using 1
      apply congrArg (FifthChildRootLaw.conditionalMean N n Q r q.val (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) s)
      funext a
      split <;> rename_i h <;> simp only [h,if_true,if_false])
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (rationalUnion defic grid) _) (by norm_num))

theorem harmonicActive (N : ℕ) : (∑q : Active N, (1:ℝ)/(q.val:ℝ))≤1+log (childY N:ℝ) := by
  have subset : activePrimes N⊆Icc 1 (childY N) := by
    intro q h
    obtain ⟨_,u⟩ := mem_Ioc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨(mem_filter.mp h).2.pos,u⟩
  have e := harmonic_le_one_add_log (childY N)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at e
  simp only [Rat.cast_inv,Rat.cast_natCast] at e
  rw [show (univ : Finset (Active N))=(activePrimes N).attach from Finset.univ_eq_attach (activePrimes N)]
  rw [show (∑q∈(activePrimes N).attach,(1:ℝ)/(q.val:ℝ))=∑q∈activePrimes N,(1:ℝ)/(q:ℝ) by
    exact sum_attach (activePrimes N) (fun q : ℕ => (1:ℝ)/(q:ℝ))]
  exact (sum_le_sum_of_subset_of_nonneg subset (fun q _ _ => div_nonneg zero_le_one (Nat.cast_nonneg q))).trans
    (by simpa only [one_div] using e)

private theorem harmonicCost : ∀ᶠ N : ℕ in atTop, 1+log (childY N:ℝ)≤exp (ShortDescent.rate N) := by
  filter_upwards [geometry,FifthChildRationalPopulation.childExponent,Dtop.eventually_ge_atTop (exp 1),
    Dtop.eventually (TiltedLimits.logBudget 3 (by norm_num : (0:ℝ)<13/100))] with N g child large price
  have d0 := zero_lt_one.trans_le g.1
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1
  have x1 : 1≤FifthOwnRationalPopulation.rootScale N := one_le_rpow g.1 (by norm_num)
  have W0 : 0<FifthOwnRationalPopulation.workScale N := mul_pos (zero_lt_one.trans_le x1) (zero_lt_one.trans_le H1)
  have w := (le_mul_of_one_le_left W0.le x1).trans_eq (FifthOwnRationalPopulation.rootIdentity g.1 g.2.1)
  have logN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have n2 : log (N:ℝ)≤(D N)^2 := by
    rw [logN,pow_two]
    exact mul_le_mul_of_nonneg_left g.2.2.2.2 d0.le
  have top : 1+log (childY N:ℝ)≤2*(D N)^2 := by
    linarith only [child.2.1,w,n2,W0,one_le_pow₀ (n := 2) g.1]
  apply top.trans
  apply (log_le_log_iff (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos d0)) (exp_pos _)).mp
  rw [log_mul (by norm_num) (pow_ne_zero _ d0.ne'),log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  have dlog : 1≤log (D N) := by rw [←log_exp (1:ℝ)];exact log_le_log (exp_pos _) large
  change 3 * log (D N) ≤ ShortDescent.rate N at price
  linarith only [price,dlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (P n : ℕ),PrintedOctave N P → n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ∀q : Active N,ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      (∑q : Active N,
        by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
           exact FifthIncomingRough.weightedLoss C N n q.val P base.form large sp (keep q))≤exp (-(27*ShortDescent.rate N)) := by
  obtain ⟨C,C0,mark⟩ := activeMarks rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [mark,actualEnergy rh grh,activeIncoming,geometry,FifthIncomingClosed.exponentialRate,harmonicCost]
    with N mark en map geo decay harmonic
  intro P n band degree rough F monic irr fd base large sp keep
  have d := zero_lt_one.trans_le geo.1
  have price0 : 0≤rateFactor N := mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg d.le _)) (sqrt_nonneg _)
  let I := Active N
  let loss (q : I) : ℝ := by
    letI : Fact q.val.Prime := ⟨(activeData q).1⟩
    exact FifthIncomingRough.weightedLoss C N n q.val P base.form large sp (keep q)
  have one (q : I) : loss q≤rateFactor N*(1/(q.val:ℝ)) := by
    letI : Fact q.val.Prime := ⟨(activeData q).1⟩
    let qi : Incoming N := ⟨q.val,map q⟩
    have bound := debitAtRoot large sp base.form (keep q) (FifthIncomingRough.bad C N n q.val base.form) (price N)
      (mark n degree rough q F monic irr fd base large sp)
      (en P n band degree rough qi F monic irr fd base large sp (keep q))
    have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (Fact.out : q.val.Prime).pos
    rw [abs_of_nonneg (div_nonneg (rpow_nonneg d.le _) q0.le)] at bound
    exact bound.trans_eq (by unfold rateFactor;ring)
  have sum := sum_le_sum (s:=(univ : Finset I)) (fun q _ => one q)
  rw [←mul_sum] at sum
  have harmonicBound := (harmonicActive N).trans harmonic
  have tail : rateFactor N≤exp (-(28*ShortDescent.rate N)) := by linarith only [price0,decay]
  refine sum.trans ((mul_le_mul tail harmonicBound ?_ (exp_pos _).le).trans_eq ?_)
  · exact sum_nonneg (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
  · rw [←exp_add]
    congr 1
    ring

end FifthActiveDebit

#print axioms FifthActiveDebit.activeMarks
#print axioms FifthActiveDebit.original
