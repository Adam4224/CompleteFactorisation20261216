module

public import MainRoutedTopBudget
public import FifthIncomingRough

@[expose] public section

/-! Astra 6.2. Positive weighted energy on the single original field,
on each complete band of the two printed top source windows. -/
noncomputable section
namespace MainRoutedTopEnergy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule MainRoutedTopBudget
open FifthIncomingAllPrimes (Incoming incomingData)
open MainRoutedRational (lowEdge)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000

theorem tagRough {N p : ℕ} (hp : p≤sourceUpper N) : p≤FifthOwnSeparated.roughCutoff N := by
  apply hp.trans
  unfold sourceUpper FifthOwnSeparated.roughCutoff
  apply Nat.pow_le_pow_right (by decide : 0<2)
  omega

theorem pointUnit : ∀ᶠ N : ℕ in atTop,
    ∀(j : Fin 5) (s : ℕ),Bands N j s → ∀(q n Q r : ℕ) (F : Polynomial (ZMod 2))
      (base : BaseFamily N n (M N) F),
      (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      F.Monic → Irreducible F → F.natDegree=n+2 → Q∈fieldPrimes (M N) → r∈offsets (M N) →
      ∀(t : ZMod q) (v : ℕ×ℕ), v∈sourcePoints q (y N) (M N) (V N) (lowEdge s) Q r t →
        IsCoprime (FieldIncidences.evaluation (base.form Q r) v) (FifthSourceUnit.step Q r v) := by
  filter_upwards [MainRoutedTopNormalization.bandTags,FifthOwnSource.prices,
    FifthOwnSeparated.coefficientPrices] with N tags py coeff
  intro j s band q n Q r F base rough mon irr fd hQ hr t v hv
  let P := lowEdge s
  with_reducible
    obtain ⟨p,hp,own⟩ := @FifthIncomingRough.tagProjection q (y N) (M N) (V N) P Q r t v hv
  have hi := (FifthOwnSeparated.samplingPrimeAbove N Q coeff.1 coeff.2.1 hQ).2
  obtain ⟨_,_,_,anchor,binary⟩ := base.valid Q hQ r hr
  change baseForm 2 (base.form Q r)=F at binary
  change FieldIncidences.evaluation (base.form Q r) (r,Q)=N at anchor
  with_reducible
    exact @FifthSourcePairCase.ownBaseUnit n (y N) (M N) (V N) P p Q r N
      (FifthOwnSeparated.roughCutoff N) (base.form Q r) hp hQ hr
      (tagRough ((tags j s band).2 p hp).2) py.2.1 hi rough anchor
      (binary.symm ▸ irr) (binary.symm ▸ mon) (binary.symm ▸ fd) v own

theorem markedPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (b n : ℕ), route j=0 → Bands N j b → n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀qv : Incoming N,∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (Q : ℕ), Q∈fieldPrimes (M N) → ∀r∈offsets (M N),∀s : ZMod qv.val,
      admissible qv.val Q r s → ∀v∈sourcePoints qv.val (y N) (M N) (V N) (lowEdge b) Q r s,
      ∀w∈sourcePoints qv.val (y N) (M N) (V N) (lowEdge b) Q r s, v≠w →
      letI : Fact qv.val.Prime := ⟨(incomingData qv).1⟩
      SamplerTransfer.vector (originalSampler N large sp).mean (n+2)
        (fun xs=>sourcePointTest qv.val (childY N) Q r (base.form Q r) s v xs*
          sourcePointTest qv.val (childY N) Q r (base.form Q r) s w xs)≤
        ((12*(N.size:ℝ)^30760+1)*(incomingDensity N qv.val)^2)/(qv.val:ℝ) := by
  filter_upwards [FifthSourcePositiveRows.finiteMarkedPairOfUnits rh grh 1 zero_lt_one,
    FifthOwnSeparated.coefficientPrices,diagonalBudgets rh,MainRoutedTopNormalization.actual rh,
    pointUnit,qRanges,timeTop.eventually_ge_atTop 10] with N pair prices diagonal norm unitsAt ranges Hbig
  intro j b n top band degree rough qv F monic irr deg base large sp
  let P := lowEdge b
  let q := qv.val
  letI : Fact q.Prime := ⟨(incomingData qv).1⟩
  let M := M N
  let V := V N
  let y := y N
  let _c := incomingDensity N q
  have qprime : q.Prime := Fact.out
  have q2 : 2<q := by
    by_contra! h
    have e := log_le_log (Nat.cast_pos.mpr qprime.pos) (show (q:ℝ)≤2 by exact_mod_cast h)
    linarith only [Hbig,(ranges qv).1,e,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨h,_,_,qvWidth,_,a0,c0,_,budget,wcap⟩ := norm j b q top band qprime.pos (incomingData qv).2.2
  obtain ⟨diag,finite⟩ := diagonal j b top band qv
  have units (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (s : ZMod q)
      (v : ℕ×ℕ) (hv : v∈sourcePoints q y M V P Q r s) :
      IsCoprime (FieldIncidences.evaluation (base.form Q r) v) (FifthSourceUnit.step Q r v) := by
    with_reducible exact unitsAt j b band q n Q r F base rough monic irr deg hQ hr s v hv
  let u := originalSampler N large sp
  have su : u.σ=ShortScorePhysicalWidth.sigma N := rfl
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr qprime.pos
  have dj : n+2≤u.j := by change n+2≤N.size; have := prices.2.1; omega
  let _K := (N.size:ℝ)^30760
  have eqM : ShortScorePhysicalWidth.fieldM N=M := rfl
  rw [eqM] at pair
  let β := (12*_K+1)*_c^2
  have off (Q) (hQ : Q∈fieldPrimes M) (r) (hr : r∈offsets M) (s : ZMod q)
      (hs : admissible q Q r s) (v) (hv : v∈sourcePoints q y M V P Q r s)
      (w') (hw : w'∈sourcePoints q y M V P Q r s) (different : v≠w') :
      SamplerTransfer.vector u.mean (n+2)
        (fun xs => sourcePointTest q (childY N) Q r (base.form Q r) s v xs*
          sourcePointTest q (childY N) Q r (base.form Q r) s w' xs)≤β/q := by
    obtain ⟨anchor,digits,bits,eval,binary⟩ := base.valid Q hQ r hr
    let f := FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)
    have fI : Irreducible (baseForm 2 f) := by change baseForm 2 f=F at binary; rw [binary];exact irr
    have fM : (baseForm 2 f).Monic := by rw [binary];exact monic
    have fD : (baseForm 2 f).natDegree=n+2 := by rw [binary];exact deg
    simp only [BaseFamily.form] at units
    with_reducible
      have one := pair n q P Q r y (base.c Q r) (base.e Q r) degree qprime
        q2 qvWidth hQ hr (by rw [←degree];exact anchor) (by rw [←degree];exact digits) bits eval fI fM fD
        s hs v w' hv hw different (units Q hQ r hr s v hv) (units Q hQ r hr s w' hw) u su dj
    have err : exp (-((N.size:ℝ)^10))≤_c^2/q := (le_div_iff₀ qp).mpr (by rw [mul_comm];exact finite)
    apply one.trans
    have paid : 12*(_K*_c^2)/q+exp (-((N.size:ℝ)^10))≤β/q := by
      apply (add_le_add_right err _).trans_eq
      dsimp only [β]
      ring
    exact paid
  exact off

/-- The mark root is counted before any conditioning or parent selection. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (b n : ℕ), route j=0 → Bands N j b → n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀qv : Incoming N,∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
        (keep : ℕ→ℕ→ZMod qv.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      let P := lowEdge b
      letI : Fact qv.val.Prime := ⟨(incomingData qv).1⟩
      sourceCoefficientEnergy (originalSampler N large sp) qv.val (y N) (childY N) (M N) (V N) P base.form
        (fun Q r s => sourceWeight qv.val (y N) (M N) (V N) P Q r (threshold N) (keep Q r s))≤
          (66+624*(N.size:ℝ)^30760)*((D N)^(194:ℝ)/(qv.val:ℝ))^2 := by
  filter_upwards [markedPair rh grh,originalSquare rh grh,diagonalBudgets rh,poolLog rh,
    MainRoutedTopNormalization.actual rh,FifthIncomingPooledBudget.parentDenominatorLower rh]
    with N pair square diagonal pop norm den
  intro j b n top band degree rough qv F monic irr deg base large sp keep P
  let q := qv.val
  letI : Fact q.Prime := ⟨(incomingData qv).1⟩
  let M := M N
  let V := V N
  let y := y N
  let m := pool N q P
  let _c := incomingDensity N q
  have qprime : q.Prime := Fact.out
  obtain ⟨h,_,_,_,_,a0,c0,_,budget,wcap⟩ := norm j b q top band qprime.pos (incomingData qv).2.2
  obtain ⟨diag,_⟩ := diagonal j b top band qv
  obtain ⟨_,_,env,_⟩ := den
  have mp : 0<m := (pop j b top band qv).1
  have mr : sourceSquareMean q y M V P≤52*m^2 := square j b top band qv
  let a := capWeight N P h
  let w := fun Q r s => sourceWeight q y M V P Q r (threshold N) (keep Q r s)
  have wcap (Q : ℕ) (_ : Q∈fieldPrimes M) (r : ℕ) (_ : r∈offsets M) (s : ZMod q) (v : ℕ×ℕ)
      (hv : v∈sourcePoints q y M V P Q r s) (xs : List (Option ℤ)) :
      0≤w Q r s v xs ∧ w Q r s v xs≤a := by
    with_reducible exact wcap Q r s v xs (keep Q r s) hv
  let u := originalSampler N large sp
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr qprime.pos
  let K := (N.size:ℝ)^30760
  have K0 : 0≤K := pow_nonneg (Nat.cast_nonneg _) _
  let β := (12*K+1)*_c^2
  have β0 : 0≤β := mul_nonneg (add_nonneg (mul_nonneg (by norm_num) K0) zero_le_one) (sq_nonneg _c)
  have off := pair j b n top band degree rough qv F monic irr deg base large sp
  have whole := finiteWeightedEnvironment u (n+2) q y (childY N) M V P env base.form β0 mp w wcap off
  have price : (q:ℝ)*m+(q/(4*m)+β)*sourceSquareMean q y M V P≤(66+624*K)*(m*_c)^2 := by
    have h := mul_le_mul_of_nonneg_left mr (add_nonneg (div_nonneg qp.le (by positivity : 0≤4*m)) β0)
    have d := mul_le_mul_of_nonneg_right diag mp.le
    have algebra : (q/(4*m)+β)*(52*m^2)=13*q*m+52*β*m^2 := by field_simp [mp.ne'] <;> ring
    rw [algebra] at h
    calc
      _ ≤ (q:ℝ)*m+(13*q*m+52*β*m^2) := add_le_add_right h _
      _ = 14*(q*m)+52*β*m^2 := by ring
      _ ≤ 14*(m*_c^2*m)+52*β*m^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left d (by norm_num)) _
      _ = _ := by dsimp only [β]; ring
  have affine := whole.trans (mul_le_mul_of_nonneg_left price (sq_nonneg a))
  rw [show a^2*((66+624*K)*(m*_c)^2)=(66+624*K)*(a*(m*_c))^2 by ring] at affine
  exact affine.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg a0 (mul_nonneg mp.le c0.le)) budget 2)
    (add_nonneg (by norm_num) (mul_nonneg (by norm_num) K0)))


#print axioms MainRoutedTopEnergy.original
end MainRoutedTopEnergy
