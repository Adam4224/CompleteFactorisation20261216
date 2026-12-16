module

public import AuxiliaryCleanInternal
public import AuxiliaryScheduleBounds

@[expose] public section

/-! Astra 6.2. The native auxiliary failure mass across one row,
including pass-through labels on the unchanged coefficient tape. -/
noncomputable section
namespace AuxiliaryRowRecurrence
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryCleanTape AuxiliaryScheduleBounds AuxiliaryChildDebit
open AuxiliaryIncomingReferenceBudget
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7600000
set_option maxRecDepth 15500

abbrev State := (q : ℕ)→Mask q

def withRow {n : ℕ} (R : Row) (N : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (later : State) : State :=
  fun l Q r s xs=>if l≤childCap R N then later l Q r s xs
    else AuxiliaryCleanInternal.failed R N f (fun q=>later q.val) Q r s xs

def term {n M : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : State) (l : ℕ) : ℝ :=
  if h:l.Prime then
    letI : Fact l.Prime := ⟨h⟩
    childMass (M:=M) u f (a l)/(l:ℝ)
  else 0

def total {n M : ℕ} (N cap : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : State) : ℝ :=
  ∑l∈intervalPrimes (alphabet mainD AuxiliaryPrintedProfile.a N) cap,term (M:=M) u f a l

theorem termEq {n M l : ℕ} [Fact l.Prime] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : State) :
    term (M:=M) u f a l=childMass (M:=M) u f (a l)/(l:ℝ) := dif_pos Fact.out

theorem childEq {n M N : ℕ} {R : Row} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : State) :
    total (M:=M) N (childCap R N) u f a=∑q : Child R N,childMass (M:=M) u f (a q.val)/(q.val:ℝ) := by
  unfold total
  change (∑q∈children R N,term (M:=M) u f a q)=_
  rw [show (univ : Finset (Child R N))=(children R N).attach from Finset.univ_eq_attach _,
    ←sum_attach (children R N) (term (M:=M) u f a)]
  exact sum_congr rfl (fun q _=>termEq u f a)

theorem pass {n N : ℕ} {R : Row} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : State)
    (cuts : alphabet mainD AuxiliaryPrintedProfile.a N≤childCap R N ∧ childCap R N≤parentCap R N) :
    total (M:=height d N) N (parentCap R N) u f (withRow R N f a)=
      total (M:=height d N) N (childCap R N) u f a+
      AuxiliaryCleanInternal.failedMass R N (active R N) u f (fun q=>a q.val) := by
  unfold total
  rw [splitPrimes cuts.1 cuts.2,sum_union disjointPrimes]
  congr 1
  · apply sum_congr rfl
    intro l hl
    have curr := (mem_Ioc.mp (mem_filter.mp hl).1).2
    letI : Fact l.Prime := ⟨(mem_filter.mp hl).2⟩
    have phase : withRow R N f a l=a l := by
      funext Q r s xs
      unfold withRow
      exact if_pos curr
    rw [termEq,termEq,phase]
  · have expLe : exponent R N≤parentExp R N := by
      by_contra! h
      exact not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) h) cuts.2
    change (∑l∈intervalPrimes (2^exponent R N) (2^parentExp R N),term _ _ _ _)=_
    rw [←octaveSum expLe]
    unfold active AuxiliaryCleanInternal.failedMass
    apply sum_congr rfl
    intro k hk₀
    rw [show (univ : Finset (AuxiliaryCleanInternal.Parent k))=(band k).attach from Finset.univ_eq_attach _,
      ←sum_attach (band k) (term (M:=height d N) u f (withRow R N f a))]
    apply sum_congr rfl
    intro l _
    have lo : childCap R N<l.val := by
      have hk := (mem_filter.mp l.property).1
      have u := (mem_Ioc.mp hk).1
      have hK : exponent R N≤k := (mem_Ico.mp hk₀).1
      exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hK).trans_lt u
    rw [termEq]
    have phase : withRow R N f a l.val=AuxiliaryCleanInternal.failed R N f (fun q=>a q.val) := by
      funext Q r s xs
      unfold withRow
      exact if_neg (not_le_of_gt lo)
    rw [phase]
    unfold childMass
    have eq :
        (fun Q r (s : ZMod l.val) xs=>if AuxiliaryCleanInternal.failed R N f (fun q=>a q.val) Q r s xs
          then (1:ℝ)/(l.val:ℝ) else 0)=
        (fun Q r (s : ZMod l.val) xs=>(1/(l.val:ℝ))*
          (if AuxiliaryCleanInternal.failed R N f (fun q=>a q.val) Q r s xs then 1 else 0)) := by
      funext Q r s xs
      split <;> simp
    rw [eq,scaleOnMarks]
    ring

theorem markedCap (rh : RiemannHypothesis) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(n q : ℕ) [Fact q.Prime],
    alphabet mainD AuxiliaryPrintedProfile.a N≤q → q≤parentCap R N →
    ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (b : Mask q),
    childMass (M:=height d N) (AuxiliaryActualRootLaw.sampler N large) f b≤6 := by
  filter_upwards [AuxiliaryActualRootLaw.guards,scales row,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually AuxiliaryFieldGeometry.priceSmall]
    with N guard scales M32 Mprice
  intro n q inst lo hi large f b
  let M := height d N
  let u := AuxiliaryActualRootLaw.sampler N large
  have env : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 Mprice)
  obtain ⟨q2,wide,sml⟩ := guard q lo (hi.trans scales.2.2.2.2.1)
  have t := MainInternalMarked.weighted u M f q2 wide sml (fun _ _ (_ : ZMod q)=>1) (fun _ _ _ _ _ _=>zero_le_one)
  rw [←AuxiliaryActualRootLaw.avgEq (fun _ (_ : ℕ×ZMod q)=>1)] at t
  have top := t.trans (mul_le_mul_of_nonneg_left (AuxiliaryOriginalMoment.avgConst (q:=q) zero_le_one env)
    (by norm_num : (0:ℝ)≤6))
  apply le_trans _ (top.trans_eq (mul_one _))
  apply orderedOnMarks
  intro Q _ r _ s xs _
  change (if b Q r s xs then (1:ℝ) else 0)≤1
  split <;> norm_num

theorem chargeBound {R : Row} {N : ℕ} (geo : 1≤D N) (big : 6≤D N)
    (hC : 125*(4*AuxiliaryOuterBand.factor 1)*AuxiliaryCleanSource.charge≤D N)
    (hH : (∑q : Child R N,(1:ℝ)/(q.val:ℝ))≤(D N)^3)
    (b : Child R N→ℝ) (b0 : ∀q,0≤b q) (bU : ∀q,b q≤6) :
    let E := ∑q : Child R N,b q/(q.val:ℝ)
    E≤(D N)^3*sqrt E ∧
    AuxiliaryCleanSource.charge*(∑q : Child R N,AuxiliarySameFieldIncoming.constant N q.val*sqrt (b q))≤(D N)^135*sqrt E := by
  intro E
  let d := D N
  let H := ∑q : Child R N,(1:ℝ)/(q.val:ℝ)
  let A := 125*(4*AuxiliaryOuterBand.factor 1)
  let c := AuxiliaryCleanSource.charge
  have c0 : 0≤c := AuxiliaryCleanSource.charge_pos.le
  have A0 : 0≤A := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) ((exp_pos _).le.trans (le_max_left _ _)))
  have dp := zero_lt_one.trans_le geo
  have E0 : 0≤E := sum_nonneg (fun q _=>div_nonneg (b0 q) (Nat.cast_nonneg _))
  have Ebound : E≤6*H := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (bU q) (Nat.cast_nonneg _)
  have h6 : 6*d^3≤d^6 := by
    have b : 6≤d^3 := big.trans (le_self_pow₀ geo (by decide))
    exact (mul_le_mul_of_nonneg_right b (pow_nonneg dp.le _)).trans_eq (by ring)
  have eTop : sqrt E≤d^3 := (sqrt_le_iff.mpr ⟨pow_nonneg dp.le _,by
    rw [←pow_mul]
    exact (Ebound.trans (mul_le_mul_of_nonneg_left hH (by norm_num))).trans h6⟩)
  refine ⟨(sq_sqrt E0).symm.le.trans (by rw [pow_two];exact mul_le_mul_of_nonneg_right eTop (sqrt_nonneg _)),?_⟩
  have hTop : sqrt H≤d^2 := (sqrt_le_iff.mpr ⟨sq_nonneg _,by
    rw [←pow_mul]
    exact hH.trans (pow_le_pow_right₀ geo (by decide))⟩)
  have eq : (∑q : Child R N,AuxiliarySameFieldIncoming.constant N q.val*sqrt (b q))=
      (A*d^132)*(∑q : Child R N,sqrt (b q)/(q.val:ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    unfold AuxiliarySameFieldIncoming.constant
    change 125*(4*AuxiliaryOuterBand.factor 1*d^(132:ℝ)/(q.val:ℝ))*sqrt (b q)=_
    rw [show (132:ℝ)=(132:ℕ) by norm_num,rpow_natCast]
    dsimp only [A]
    ring
  rw [eq]
  have s := (reciprocalSchwarz b b0).trans (mul_le_mul_of_nonneg_right hTop (sqrt_nonneg _))
  have m := mul_le_mul_of_nonneg_left s (mul_nonneg A0 (pow_nonneg dp.le 132))
  apply (mul_le_mul_of_nonneg_left m c0).trans
  have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg dp.le 134)) (sqrt_nonneg E)
  convert p using 1 <;> ring!


def δ (N : ℕ) : ℝ := (D N)^(-6*B N)
def coefficient (N : ℕ) : ℝ := (D N)^140

theorem step (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (isInternal : R.source=false) :
    ∀ᶠ N : ℕ in atTop,∀n : ℕ,n+2=degree d N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD AuxiliaryPrintedProfile.a N → ¬l∣N) →
    (∀q : Child R N,¬q.val∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size) (a : State),
    let u := AuxiliaryActualRootLaw.sampler N large
    let M := height d N
    let f := base.form
    let E := total (M:=M) N (childCap R N) u f a
    total (M:=M) N (parentCap R N) u f (withRow R N f a)≤coefficient N*(δ N+sqrt E) := by
  let C := 96+AuxiliaryObservedHalfTail.constant 1
  let A := 125*(4*AuxiliaryOuterBand.factor 1)*AuxiliaryCleanSource.charge
  filter_upwards [AuxiliaryCleanInternal.original rh grh row isInternal,markedCap rh row,rowCuts row,
    scaleCaps row,geometry,Dtop.eventually_ge_atTop (max 6 (max C A))] with N clean mcap cuts scales geo big
  intro n deg rough noDiv B₂ mon irr bd base large a u M f E
  let b := fun q : Child R N=>childMass (M:=M) u f (a q.val)
  have b0 (q : Child R N) : 0≤b q := massNonneg u f (a q.val)
  have bU (q : Child R N) : b q≤6 :=
    mcap n q.val (childBounds q).1 ((childBounds q).2.trans cuts.2) large f (a q.val)
  have h := (harmonicChild (R:=R) N).trans scales.2
  have ch := chargeBound (R:=R) (N:=N) geo.1 ((le_max_left _ _).trans big)
    ((le_max_right _ _).trans ((le_max_right _ _).trans big)) h b b0 bU
  have hc : C≤D N := (le_max_left _ _).trans ((le_max_right _ _).trans big)
  have d2 : (2:ℝ)≤D N := (by norm_num : (2:ℝ)≤6).trans ((le_max_left _ _).trans big)
  have d0 := zero_le_one.trans geo.1
  have δ0 : 0≤δ N := rpow_nonneg d0 _
  have cut := clean n deg rough noDiv B₂ mon irr bd base large (fun q=>a q.val) (active R N) (fun _ h=>h)
  change _≤((active R N).card:ℝ)*C*δ N+_ at cut
  rw [pass u f a cuts]
  change E+_≤_
  have Eq : E=∑q : Child R N,b q/(q.val:ℝ) := childEq u f a
  rw [←Eq] at ch
  have e1 : ((active R N).card:ℝ)*C*δ N≤(D N)^4*δ N := by
    have z := mul_le_mul scales.1 hc (by
      change 0≤96+AuxiliaryObservedHalfTail.constant 1
      unfold AuxiliaryObservedHalfTail.constant
      positivity) (pow_nonneg d0 _)
    exact (mul_le_mul_of_nonneg_right z δ0).trans_eq (by ring)
  have e2 : AuxiliaryCleanSource.charge*(((active R N).card:ℝ)*
      ∑q : Child R N,AuxiliarySameFieldIncoming.constant N q.val*sqrt (b q))≤(D N)^138*sqrt E := by
    have z0 (q : Child R N) : 0≤AuxiliarySameFieldIncoming.constant N q.val := by
      unfold AuxiliarySameFieldIncoming.constant
      exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        ((exp_pos _).le.trans (le_max_left _ _))) (rpow_nonneg d0 _)) (Nat.cast_nonneg _))
    have p := mul_le_mul scales.1 ch.2 (mul_nonneg AuxiliaryCleanSource.charge_pos.le
      (sum_nonneg (fun q _=>mul_nonneg (z0 q) (sqrt_nonneg _))))
      (pow_nonneg d0 _)
    convert p using 1 <;> ring
  have sumPrice : (D N)^3+(D N)^138≤(D N)^140 := by
    have a := pow_le_pow_right₀ geo.1 (show 3≤138 by decide)
    have b := mul_le_mul_of_nonneg_right d2 (pow_nonneg d0 138)
    have eq : (D N)*(D N)^138=(D N)^139 := by ring
    rw [eq] at b
    have last := pow_le_pow_right₀ geo.1 (show 139≤140 by decide)
    linarith only [a,b,last]
  calc
    _ ≤ (D N)^3*sqrt E+((D N)^4*δ N+(D N)^138*sqrt E) := add_le_add ch.1 (cut.trans (add_le_add e1 e2))
    _ = (D N)^4*δ N+((D N)^3+(D N)^138)*sqrt E := by ring
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ geo.1 (show 4≤140 by decide)) δ0)
      (mul_le_mul_of_nonneg_right sumPrice (sqrt_nonneg _))).trans_eq (by unfold coefficient;ring)

theorem source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (isSource : R.source=true) :
    ∀ᶠ N : ℕ in atTop,∀(n p : ℕ),n+2=degree d N → 0<p → N.Coprime p → p≤parentCap R N →
    (∀l : ℕ,l.Prime → l≤alphabet mainD AuxiliaryPrintedProfile.a N → ¬l∣N) →
    (∀q : Child R N,¬q.val∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (large : 64≤N.size) (a : State),
    let u := AuxiliaryActualRootLaw.sampler N large
    let M := height d N
    let f := base.form
    let E := total (M:=M) N (childCap R N) u f a
    tapeMean u M (n+2) (fun Q r xs=>if AuxiliaryCleanSource.failed R N p f (fun q=>a q.val) Q r xs then 1 else 0)≤
      coefficient N*(δ N+sqrt E) := by
  let C := 16+AuxiliaryObservedHalfTail.constant 1
  let A := 125*(4*AuxiliaryOuterBand.factor 1)*AuxiliaryCleanSource.charge
  filter_upwards [AuxiliaryCleanSource.original rh grh row isSource,markedCap rh row,rowCuts row,
    scaleCaps row,geometry,Dtop.eventually_ge_atTop (max 6 (max C A))] with N clean mcap cuts scales geo big
  intro n p deg pp tag pP rough noDiv B₂ mon irr bd base large a u M f E
  let b := fun q : Child R N=>childMass (M:=M) u f (a q.val)
  have b0 (q : Child R N) : 0≤b q := massNonneg u f (a q.val)
  have bU (q : Child R N) : b q≤6 :=
    mcap n q.val (childBounds q).1 ((childBounds q).2.trans cuts.2) large f (a q.val)
  have h := (harmonicChild (R:=R) N).trans scales.2
  have ch := chargeBound (R:=R) (N:=N) geo.1 ((le_max_left _ _).trans big)
    ((le_max_right _ _).trans ((le_max_right _ _).trans big)) h b b0 bU
  have hc : C≤D N := (le_max_left _ _).trans ((le_max_right _ _).trans big)
  have Eq : E=∑q : Child R N,b q/(q.val:ℝ) := childEq u f a
  rw [←Eq] at ch
  have cut := clean n p deg pp tag pP rough noDiv B₂ mon irr bd base large (fun q=>a q.val)
  change _≤C*δ N+_ at cut
  have first : C*δ N≤(D N)^140*δ N := mul_le_mul_of_nonneg_right
    (hc.trans (le_self_pow₀ geo.1 (by decide : (140:ℕ)≠0))) (rpow_nonneg (zero_le_one.trans geo.1) _)
  have second : (D N)^135*sqrt E≤(D N)^140*sqrt E :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ geo.1 (by decide)) (sqrt_nonneg _)
  exact cut.trans ((add_le_add first (ch.2.trans second)).trans_eq (by unfold coefficient;ring))

end AuxiliaryRowRecurrence
#print axioms AuxiliaryRowRecurrence.pass
#print axioms AuxiliaryRowRecurrence.chargeBound

#print axioms AuxiliaryRowRecurrence.step
#print axioms AuxiliaryRowRecurrence.source
