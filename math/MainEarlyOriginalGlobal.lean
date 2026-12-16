module

public import MainEarlyOriginalMoment
public import MainSourceGlobalAccounting

@[expose] public section

/-! Astra 6.2. Both original-law normalizations for every fixed tag
in a complete octave of the first three source windows. -/
noncomputable section
namespace MainEarlyOriginalGlobal
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming MainRoutedSchedule
open OriginalMainLocalCount FifthOwnRationalPopulation MainRoutedRational
open scoped Classical Topology BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

private theorem atPoint (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s p : ℕ),j.val<3 → Bands N j s →
    p∈FifthIncoming.sourcePrimes (lowEdge s) →
    ∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),
    ∀x∈MainRoutedRaw.rationalPoints N j p Q r,
      MainRoutedOwnNative.density N j Q r x≤AuxiliaryOuterBand.factor 1*MainRoutedEarlyNormalization.density N j 1 ∧
      MainRoutedEarlyNormalization.density N j 1≤AuxiliaryOuterBand.factor 1*MainRoutedOwnNative.density N j Q r x:=by
  filter_upwards [MainRoutedEarlyPointPrices.compare rh grh] with N across
  intro j s p early band hp Q hQ r hr x hx
  have own:=@MainRoutedEarlyOwnReference.ownMembership N (lowEdge s) p Q r j hp x hx
  have val:=across j s 1 early band (by decide) (Nat.one_le_of_lt (Nat.pow_pos (by decide))) Q hQ r hr 0 x own
  rw [MainRoutedEarlyOwnReference.densityEq] at val
  exact val

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (j : Fin 5) (p : ℕ),n+2=mainDegree N → j.val<3 → Tagged N j p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) → ∀ A : BaseFamily N n,
    let M:=fieldHeight N
    let σ:=ShortScorePhysicalWidth.sigma N
    let f:=fieldForm A
    let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (f Q r) xs).card:ℝ)
    let μ:=fun Q r=>MainRoutedRaw.μ N n j p Q r (f Q r)
    let T:=fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs)^2)
    let v:=MainRoutedEarlyNormalization.density N j 1
    let m:=reference (rationalCutoff N) M (sourceWidth N j) p
    let C:=AuxiliaryOuterBand.factor 1
    0<originalMean M μ ∧ m*v/(8*C)≤originalMean M μ ∧
    originalMean M T/(originalMean M μ)^2≤64*C^2*(260*C^2+1) ∧
    originalMean M (fun Q r=>T Q r/(μ Q r)^2)≤35 := by
  filter_upwards [MainEarlyOriginalMoment.original rh grh,MainEarlyOriginalEnergy.onGoodSquare rh grh,
    MainSourceRareRational.original rh 4,MainRoutedOwn.originalPopulation rh,
    atPoint rh grh,MainRoutedEarlyNormalization.densityRatio rh,
    FifthIncomingPooledBudget.parentDenominatorLower rh,FifthOwnSeparated.coefficientPrices,timeTop.eventually_ge_atTop 1] with N fibre good rare pop across density env sizes H1
  intro n j p dn early tag rough A M σ f Z μ T v m C
  let B:=bad (ShortDescent.angleBins N) (rationalCutoff N) M (sourceWidth N j) p
  let cnt:=fun Q r=>((MainRoutedRaw.rationalPoints N j p Q r).card:ℝ)
  let P:=OriginalFiniteCoefficientLaw.vectors σ N.size sizes.2.2.1 ((by decide : 0<64).trans_le sizes.1) (n+2)
  obtain ⟨pp,s,band,window⟩:=tag
  have tag : Tagged N j p:=⟨pp,s,band,window⟩
  have hp:=MainRoutedOwnNative.tagMembership pp window
  have one : 1≤childCeiling N j:=Nat.pow_pos (by decide)
  have floor:= (density j s 1 early band (by decide) one).1
  have posv : 0<v:=(exp_pos _).trans_le floor
  have posC : 0<C:=(exp_pos _).trans_le (le_max_left _ _)
  have base:=rare j p tag
  have posm : 0<m:=base.1
  have tiny : exp (-(4*H N))≤1/2:=by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [H1,add_one_le_exp (4*H N)])
  have fit : exp (-(4*H N))≤v^2:=calc
    _ ≤ exp (-((966/1000:ℝ)*H N))^2:=by
      rw [←exp_nat_mul];apply exp_le_exp.mpr;push_cast;linarith only [H1]
    _ ≤ _:=pow_le_pow_left₀ (exp_pos _).le (by simpa only [neg_mul] using floor) 2
  have output:=MainSourceGlobalAccounting.original env.2.2.1 B cnt μ T v m C posv posm posC base.2.2.2
    (base.2.1.trans tiny) (base.2.2.1.trans (mul_le_mul_of_nonneg_right fit (sq_nonneg _))) (fun Q hQ r hr=>by
      have ht (xs) : 0≤Z Q r xs ∧ Z Q r xs≤cnt Q r:=⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card
        (MainRoutedRaw.ordinarySubset _ _ _ _ _ _ _ xs))⟩
      have uEq : P.mean (Z Q r)=μ Q r:=OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
      have tEq : P.mean (fun xs=>(Z Q r xs)^2)=T Q r:=OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
      have tz : T Q r≤(cnt Q r)^2:=tEq.ge.trans ((P.mono (g:=fun _=>(cnt Q r)^2)
        (fun xs _=>pow_le_pow_left₀ (ht xs).1 (ht xs).2 2)).trans_eq (P.mean_const _))
      refine ⟨(P.mean_nonneg (fun xs _=>(ht xs).1)).trans_eq uEq,tz,?_⟩
      intro valid
      let S:=MainRoutedRaw.rationalPoints N j p Q r
      let d:=MainRoutedOwnNative.density N j Q r
      let ref:=∑x∈S,d x
      have hit:=good n j p Q r dn early tag rough hQ hr valid (A Q hQ r hr)
      have eq : f Q r=(A Q hQ r hr).form:=fieldForm_at _ _ _
      have hh : (7/8:ℝ)*ref≤μ Q r:=by dsimp only [μ];rw [eq];exact hit.2.1
      have sq : T Q r≤26*ref^2:=by dsimp only [T,Z];rw [eq];exact hit.2.2
      have point (x : ℕ×ℕ) (hx : x∈S) : d x≤C*v ∧ v≤C*d x:=across j s p early band hp Q hQ r hr x hx
      have lo:=sum_le_sum (s:=S) (fun x hx=>(point x hx).2)
      have hi:=sum_le_sum (s:=S) (fun x hx=>(point x hx).1)
      simp only [sum_const,nsmul_eq_mul,←mul_sum] at lo hi
      change (cnt Q r)*v≤C*ref at lo
      change ref≤cnt Q r*(C*v) at hi
      have hcnt : m/2≤cnt Q r:=((pop j p tag).2.1 Q hQ r hr valid).1
      constructor
      · apply (div_le_iff₀ (show 0<4*C from mul_pos (by norm_num) posC)).mpr
        have t:=mul_le_mul_of_nonneg_right hcnt posv.le
        have h:=mul_le_mul_of_nonneg_left hh posC.le
        nlinarith only [t,lo,h,hit.1,posC,mul_pos posC hit.1]
      · have charge:=pow_le_pow_left₀ hit.1.le hi 2
        exact sq.trans ((mul_le_mul_of_nonneg_left charge (by norm_num : (0:ℝ)≤26)).trans_eq (by ring)))
  exact ⟨(div_pos (mul_pos posm posv) (mul_pos (by norm_num) posC)).trans_le output.1,output.1,output.2,
    fibre n j p dn early tag rough A⟩
end MainEarlyOriginalGlobal
#print axioms MainEarlyOriginalGlobal.original
