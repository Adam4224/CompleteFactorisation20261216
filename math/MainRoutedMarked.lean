module

public import MainRoutedRational
public import OriginalMainRootedResidual
public import OriginalMainNearTape

@[expose] public section

/-! Astra 6.2. Identify tagged source points with the physical point classes
used in the original root-conditioned signed transfer. -/
noncomputable section
namespace MainRoutedMarked
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational
open FifthOwnRationalPopulation (fieldHeight rationalCutoff)
open FifthHighBoxes (nextBits E)
open scoped Classical Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3100000

/-- This changes only the auxiliary proof cutoff for the rational numerator.
The incoming field, Gaussian, root, and algebraic child cutoff are identical. -/
theorem sourceSubset {q y M V P Q r : ℕ} (yp : y≤P) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (s : ZMod q) :
    sourcePoints q y M V P Q r s⊆childBox q (2*P) M V Q r s := by
  intro w hw
  obtain ⟨_,ab,cop,_,db,hit⟩ := sourcePointGeometry s hQ hr hw
  have cv : w.1<V := ab.trans_le (denominatorLe db)
  obtain ⟨_,hv,eq,_⟩ := mem_filter.mp hw
  let z := r*w.2-Q*w.1
  have eqv : PhysicalRationalHistogram.numerator Q r 1 w=z := by
    simp [PhysicalRationalHistogram.numerator,z]
  rw [eqv] at hv eq
  have num : ∃p∈sourcePrimes P,∃k∈tagNumerators q y M V p,z=p*k := by
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hv
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    exact ⟨p,hp,k,hk,e.symm⟩
  obtain ⟨p,hp,k,hk,hz⟩ := num
  obtain ⟨pp,_,pP⟩ := sourcePrimeData hp
  obtain ⟨kp,lo,hi,sk,_⟩ := tagData pp.pos hk
  have zp : 0<z := hz ▸ Nat.mul_pos pp.pos kp
  have smP : SmoothIntervals.smooth (2*P) p :=
    Nat.mem_smoothNumbers'.mpr (fun l lp ld => by
      rcases (Nat.dvd_prime pp).mp ld with one | same
      · exact (lp.ne_one one).elim
      · exact same ▸ Nat.lt_succ_of_le pP)
  have smK : SmoothIntervals.smooth (2*P) k :=
    Nat.mem_smoothNumbers'.mpr (fun l lp ld =>
      (Nat.mem_smoothNumbers'.mp sk l lp ld).trans_le (Nat.succ_le_succ (yp.trans (by omega))))
  have smZ : SmoothIntervals.smooth (2*P) z := hz ▸ Nat.mul_mem_smoothNumbers smP smK
  have geo : Q*w.1<r*w.2 := (Nat.lt_add_of_pos_right zp).trans_eq
    (by simpa only [one_mul] using eq)
  have lo' : M*V≤16*z := by rw [hz];exact lo
  have hi' : 8*z≤M*V := by rw [hz];exact hi
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr cv,db⟩,geo,lo',hi',smZ,cop,hit⟩

theorem initialStep : ∀ᶠ N : ℕ in atTop,levelBits N 1=firstBits N := by
  filter_upwards [highAtRoute] with N hi
  have p : (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ)<topBits N := hi 0 (by decide)
  simp [levelBits,nextBits,ShortDescent.proposed,firstBits,thetaTop,p]

theorem earlyDecreases : ∀ᶠ N : ℕ in atTop,∀i≤4,levelBits N (i+1)≤levelBits N i := by
  filter_upwards [levelsApprox] with N lev
  intro i hi
  have e0 : 0≤(topBits N:ℝ) := Nat.cast_nonneg _
  have c : MainRoutedSchedule.slope^(i+1)+((i+1:ℕ):ℝ)/1000000≤MainRoutedSchedule.slope^i := by
    interval_cases i <;> norm_num [MainRoutedSchedule.slope]
  have u := mul_le_mul_of_nonneg_right c e0
  have eq : (MainRoutedSchedule.slope^(i+1)+((i+1:ℕ):ℝ)/1000000)*(topBits N:ℝ)
        =MainRoutedSchedule.slope^(i+1)*(topBits N:ℝ)+((i+1:ℕ):ℝ)*(topBits N:ℝ)/1000000 := by ring
  rw [eq] at u
  exact_mod_cast ((lev (i+1)).2.trans (u.trans (lev i).1))

theorem nonzeroRoute : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,j.val<3 →
    baseBits N≤levelBits N (route j) ∧ levelBits N (route j)≤firstBits N ∧
    nextBits N (levelBits N (route j))≤levelBits N (route j) ∧
    levelBits N (route j)≤topBits N := by
  filter_upwards [earlyDecreases,initialStep] with N ed first
  intro j J
  have r : 1≤route j ∧ route j≤4 := by fin_cases j <;> norm_num [route,Matrix.cons_val_succ] at J <;> norm_num [route,Matrix.cons_val_succ]
  let i := route j
  have base : baseBits N≤levelBits N i := by
    obtain ⟨k,h⟩ : ∃k : ℕ,i=k+1 := ⟨i-1,by omega⟩
    rw [h,levelBits,nextBits,ShortDescent.proposed]
    exact le_max_left _ _
  have high : levelBits N i≤levelBits N 1 := by
    have h₁ := ed 1 (by decide)
    have h₂ := ed 2 (by decide)
    have h₃ := ed 3 (by decide)
    have hlow : 1≤ i := r.1
    have hup : i≤4 := r.2
    interval_cases i
    · exact le_rfl
    · exact h₁
    · exact h₂.trans h₁
    · exact h₃.trans (h₂.trans h₁)
  exact ⟨base,high.trans_eq first,ed i r.2,high.trans (ed 0 (by decide))⟩


open OriginalMainCalibration (Mode)
open OriginalMainRootedResidual (residual)
open FifthChildPairAtSearch (radius)
open FifthChildPointCase (value)
open FifthSourcePairCase (fixed)
open PhysicalPointTest (ref)

theorem originalSignedPairs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s n q Q r : ℕ) [Fact q.Prime] (c b : ℕ→ℤ),
    j.val<3 → Bands N j s → n+2=mainDegree N → 2<q → q≤childCeiling N j →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀k : ℕ,0<k → k≤mainDegree N → |(c k:ℝ)|≤(Q:ℝ)/2) →
    (∀k,0≤b k ∧ b k≤1) →
    let e := levelBits N (route j)
    let V := sourceWidth N j
    let f := fixed n Q r c b
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (t : ZMod q),admissible q Q r t → ∀v w : ℕ×ℕ,
    v∈sourcePoints q (rationalCutoff N) (fieldHeight N) V (lowEdge s) Q r t →
    w∈sourcePoints q (rationalCutoff N) (fieldHeight N) V (lowEdge s) Q r t →
    v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
    ∀ (o o' : Mode e (nextBits N e) ω ω0),
    let X := radius N q Q r v
    let X' := radius N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let d := ref o.ask ⌊X⌋₊ h
    let d' := ref o'.ask ⌊X'⌋₊ h'
    let u := residual N h o.ask X
    let u' := residual N h' o'.ask X'
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f t
    let T := fun a => u (value q Q r f v a)*u' (value q Q r f w a)
    let σ := ShortScorePhysicalWidth.sigma N
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    exp (-(968/1000:ℝ)*H N)≤d ∧ exp (-(968/1000:ℝ)*H N)≤d' ∧
    (o.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d) ∧
    (o'.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤d') ∧
    (∀m,|u m|≤1 ∧ |u' m|≤1) ∧
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧
    |OriginalSignedRootTape.finiteMean N.size σ R T|≤d*d'*(D N)^(-7*IntegerInputScales.B N) := by
  filter_upwards [OriginalMainRootedResidual.original rh grh ω ω0,nonzeroRoute,actualBands,actualGuards]
    with N signed internal bands geometry
  intro j s n q Q r prime c b ij bs degree q2 hq hQ hr rough anchor digits bits e V f fa irr mon deg
    t ht v w hv hw dif gap o o'
  obtain ⟨elo,ehi,enext,etop⟩ := internal j ij
  have band := bands j s bs
  have g := geometry j s bs
  have s1 : 1≤s := by
    by_contra! e
    have z : s=0 := by omega
    have l := band.routeLow
    rw [z] at l
    simp only [Nat.zero_sub,pow_zero] at l
    exact (not_lt.mpr (Nat.succ_le_of_lt (Nat.pow_pos (by decide) : 0<childCeiling N j))) l
  have pTop : 2*lowEdge s≤2^topBits N := by
    have d : 2*lowEdge s=2^s := by
      unfold lowEdge
      rw [mul_comm,←pow_succ,Nat.sub_add_cancel s1]
    rw [d]
    exact band.routeUpper.trans (Nat.pow_le_pow_right (by decide) etop)
  have qY : q≤2^e := hq.trans (Nat.pow_le_pow_right (by decide) enext)
  have A := sourceSubset (V:=V) g.tagAboveSmooth hQ hr t
  have ev : MainInternalPhysicalEndpoint.next N e (61/50)≤e := enext
  have Veq : MainInternalRational.internalWidth N e=V := rfl
  have Meq : FifthIncomingNormalization.M N=fieldHeight N := rfl
  have movePoint (x : ℕ×ℕ) (hx : x∈sourcePoints q (rationalCutoff N) (fieldHeight N) V
      (lowEdge s) Q r t) : x∈childBox q (2*lowEdge s) (FifthIncomingNormalization.M N)
      (MainInternalRational.internalWidth N e) Q r t := by
    rw [Veq,Meq]
    exact @A x hx
  have av : v∈childBox q (2*lowEdge s) (FifthIncomingNormalization.M N)
      (MainInternalRational.internalWidth N e) Q r t := by
    with_reducible exact movePoint v hv
  have aw : w∈childBox q (2*lowEdge s) (FifthIncomingNormalization.M N)
      (MainInternalRational.internalWidth N e) Q r t := by
    with_reducible exact movePoint w hw
  let O : Mode e (MainInternalPhysicalEndpoint.next N e (61/50)) ω ω0 := o
  let O' : Mode e (MainInternalPhysicalEndpoint.next N e (61/50)) ω ω0 := o'
  simpa only [O, O', f, FifthHighBoxes.nextBits, MainInternalPhysicalEndpoint.next] using! signed n e q (2*lowEdge s) Q r (61/50) c b degree elo ehi (by norm_num) (by norm_num)
      ev q2 qY hQ hr (fun _ p l => rough _ p (l.trans pTop)) anchor digits bits fa irr mon deg
      t ht v w av aw dif gap O O'

theorem originalPositivePairs (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (s n q Q r : ℕ) [Fact q.Prime] (c b : ℕ→ℤ),
    j.val<3 → Bands N j s → n+2=mainDegree N → 2<q → q≤childCeiling N j →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
    FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀k : ℕ,0<k → k≤mainDegree N → |(c k:ℝ)|≤(Q:ℝ)/2) →
    (∀k,0≤b k ∧ b k≤1) →
    let e := levelBits N (route j)
    let V := sourceWidth N j
    let f := fixed n Q r c b
    FieldIncidences.evaluation f (r,Q)=N → Irreducible (baseForm 2 f) → (baseForm 2 f).Monic →
    (baseForm 2 f).natDegree=n+2 → ∀ (t : ZMod q),admissible q Q r t → ∀v w : ℕ×ℕ,
    v∈sourcePoints q (rationalCutoff N) (fieldHeight N) V (lowEdge s) Q r t →
    w∈sourcePoints q (rationalCutoff N) (fieldHeight N) V (lowEdge s) Q r t →
    v≠w →
    ∀ (o o' : Mode e (nextBits N e) ω ω0),
    let X := radius N q Q r v
    let X' := radius N q Q r w
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    let d := ref o.ask ⌊X⌋₊ h
    let d' := ref o'.ask ⌊X'⌋₊ h'
    let P := (D N)^(300000:ℝ)
    let J := (N.size:ℝ)
    let U := (2*J+3)*(5*P+1)+1
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f t
    let σ := ShortScorePhysicalWidth.sigma N
    let u := fun a => (PhysicalPointTest.test o.ask).read (value q Q r f v a)
    let u' := fun a => (PhysicalPointTest.test o'.ask).read (value q Q r f w a)
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 ∧ exp (-H N)≤d ∧ exp (-H N)≤d' ∧
    |OriginalSignedRootTape.finiteMean N.size σ R (fun a => u a*u' a)|≤(8*(U^2+2)+1)*d*d' ∧
    |OriginalSignedRootTape.finiteMean N.size σ R u|≤(8*(U*(2*J+3)+2)+1)*d := by
  filter_upwards [OriginalMainNearTape.original rh grh ω ω0,nonzeroRoute,actualBands,actualGuards]
    with N signed internal bands geometry
  intro j s n q Q r prime c b ij bs degree q2 hq hQ hr rough anchor digits bits e V f fa irr mon deg
    t ht v w hv hw dif o o'
  obtain ⟨elo,ehi,enext,etop⟩ := internal j ij
  have band := bands j s bs
  have g := geometry j s bs
  have s1 : 1≤s := by
    by_contra! e
    have z : s=0 := by omega
    have l := band.routeLow
    rw [z] at l
    simp only [Nat.zero_sub,pow_zero] at l
    exact (not_lt.mpr (Nat.succ_le_of_lt (Nat.pow_pos (by decide) : 0<childCeiling N j))) l
  have pTop : 2*lowEdge s≤2^topBits N := by
    have d : 2*lowEdge s=2^s := by
      unfold lowEdge
      rw [mul_comm,←pow_succ,Nat.sub_add_cancel s1]
    rw [d]
    exact band.routeUpper.trans (Nat.pow_le_pow_right (by decide) etop)
  have qY : q≤2^e := hq.trans (Nat.pow_le_pow_right (by decide) enext)
  have A := sourceSubset (V:=V) g.tagAboveSmooth hQ hr t
  have ev : MainInternalPhysicalEndpoint.next N e (61/50)≤e := enext
  have Veq : MainInternalRational.internalWidth N e=V := rfl
  have Meq : FifthIncomingNormalization.M N=fieldHeight N := rfl
  have movePoint (x : ℕ×ℕ) (hx : x∈sourcePoints q (rationalCutoff N) (fieldHeight N) V
      (lowEdge s) Q r t) : x∈childBox q (2*lowEdge s) (FifthIncomingNormalization.M N)
      (MainInternalRational.internalWidth N e) Q r t := by
    rw [Veq,Meq]
    exact @A x hx
  have av : v∈childBox q (2*lowEdge s) (FifthIncomingNormalization.M N)
      (MainInternalRational.internalWidth N e) Q r t := by
    with_reducible exact movePoint v hv
  have aw : w∈childBox q (2*lowEdge s) (FifthIncomingNormalization.M N)
      (MainInternalRational.internalWidth N e) Q r t := by
    with_reducible exact movePoint w hw
  let O : Mode e (MainInternalPhysicalEndpoint.next N e (61/50)) ω ω0 := o
  let O' : Mode e (MainInternalPhysicalEndpoint.next N e (61/50)) ω ω0 := o'
  simpa only [O, O', f, FifthHighBoxes.nextBits, MainInternalPhysicalEndpoint.next] using! signed n e q (2*lowEdge s) Q r (61/50) c b degree elo ehi (by norm_num) (by norm_num)
      ev q2 qY hQ hr (fun _ p l => rough _ p (l.trans pTop)) anchor digits bits fa irr mon deg
      t ht v w av aw dif O O'


theorem rootCeilings : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,childCeiling N j≤childY N := by
  filter_upwards [earlyDecreases,initialStep] with N ed first
  intro j
  let i := route j
  have r : i≤4 := by dsimp only [i];fin_cases j <;> norm_num [route,Matrix.cons_val_succ]
  have e₁ := ed 1 (by decide)
  have e₂ := ed 2 (by decide)
  have e₃ := ed 3 (by decide)
  have e₄ := ed 4 (by decide)
  have a : levelBits N (i+1)≤levelBits N 1 := by
    interval_cases i
    · exact le_rfl
    · exact e₁
    · exact e₂.trans e₁
    · exact e₃.trans (e₂.trans e₁)
    · exact e₄.trans (e₃.trans (e₂.trans e₁))
  have b := a.trans_eq first
  exact Nat.pow_le_pow_right (by decide) b

/-- The original completed root likelihood is uniform on all five routed
sources, including the two source boxes at the initial width. -/
theorem actualRootLikelihood :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (n q Q r : ℕ) [Fact q.Prime],
    n+2=mainDegree N → 2<q → q≤childCeiling N j →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),admissible q Q r s →
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let σ := ShortScorePhysicalWidth.sigma N
    let mass := OriginalSignedRootTape.finiteMass N.size σ R
    1/(4*(q:ℝ))≤mass ∧ (q:ℝ)*mass≤3 := by
  filter_upwards [rootCeilings,FirstInternalWeightedMesh.finiteRootTransfer,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1,IntegerInputScales.geometry] with N roots transfer H1 geo
  intro j n q Q r qp degree q2 top f s admiss R σ mass
  have d : exp (-(1538*H N))≤1 := by
    rw [←exp_zero]
    exact exp_le_exp.mpr (by linarith only [H1])
  have estimate := transfer n q Q r degree q2 (top.trans (roots j)) f s admiss
    (fun _ => 0) 1 1 0 (by norm_num) d d
  have zero : |FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (σ:ℝ)) id R (fun _ => 0)|≤
      1*1*(D N)^(-8*IntegerInputScales.B N+0) := by
    simp [FibreWeights.conditioned,rpow_nonneg (zero_le_one.trans geo.1)]
  exact ⟨(estimate zero).1,(estimate zero).2.1⟩

#print axioms MainRoutedMarked.originalPositivePairs
#print axioms MainRoutedMarked.actualRootLikelihood
#print axioms MainRoutedMarked.originalSignedPairs
#print axioms MainRoutedMarked.sourceSubset
#print axioms MainRoutedMarked.nonzeroRoute
end MainRoutedMarked
