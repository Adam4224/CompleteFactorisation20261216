module

public import FifthSourcePositiveRows

@[expose] public section

/-! Astra 6.2. The first incoming weighted count on the actual fifth-source
coefficient tape, with a diagonal charge independent of a scalar smooth mean. -/
noncomputable section
namespace FifthIncomingPublic
open Finset Filter Real FifthIncoming FifthWindowCase
open scoped Classical BigOperators Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

/-- The local weighted square spends one unit on each diagonal. All
off-diagonal entries use the finite coefficient law. -/
theorem finiteWeightedLocal (u : Sampler) {d q z Q r : ℕ} [NeZero q]
    (f : FieldIncidences.Form d) (s : ZMod q) (S : Finset (ℕ×ℕ))
    {a B : ℝ} (B0 : 0≤B) (w : (ℕ×ℕ)→List (Option ℤ)→ℝ)
    (wcap : ∀v∈S,∀xs,0≤w v xs ∧ w v xs≤a)
    (off : ∀v∈S,∀v'∈S,v≠v' → SamplerTransfer.vector u.mean d
      (fun xs => sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s v' xs)≤B/q) :
    SamplerTransfer.vector u.mean d (fun xs => (∑v∈S,w v xs*sourcePointTest q z Q r f s v xs)^2)≤
      a^2*((S.card:ℝ)+(B/q)*(S.card:ℝ)^2) := by
  let p := sourcePointTest q z Q r f s
  let D := SamplerTransfer.vector u.mean d
  let A (v v' : ℕ×ℕ) (xs : List (Option ℤ)) := p v xs*p v' xs
  have units (v xs) : 0≤p v xs ∧ p v xs≤1 := sourcePointUnit f s v xs
  have diag (v) : D (A v v)≤1 := by
    have step := FiniteGaussianRoot.listOrdered u.mean u.mono d (A v v) (fun _ => 1)
      (fun xs => (mul_le_mul (units v xs).2 (units v xs).2 (units v xs).1 zero_le_one).trans_eq (one_mul 1))
    rwa [vectorConst] at step
  have price (v) (hv : v∈S) (v') (hv' : v'∈S) :
      D (A v v')≤(if v=v' then 1 else 0)+B/q := by
    by_cases eq : v=v'
    · subst v'
      rw [if_pos rfl]
      exact (diag v).trans (le_add_of_nonneg_right (div_nonneg B0 (Nat.cast_nonneg _)))
    · simpa only [if_neg eq,zero_add] using off v hv v' hv' eq
  have dom (xs : List (Option ℤ)) :
      (∑v∈S,w v xs*p v xs)^2≤a^2*(∑v∈S,∑v'∈S,A v v' xs) := by
    have pos : 0≤∑v∈S,w v xs*p v xs := sum_nonneg (fun v hv => mul_nonneg (wcap v hv xs).1 (units v xs).1)
    have le : ∑v∈S,w v xs*p v xs≤a*(∑v∈S,p v xs) := by
      rw [mul_sum]
      exact sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right (wcap v hv xs).2 (units v xs).1)
    simpa only [mul_pow,pow_two (∑ v∈S,p v xs),Finset.sum_mul_sum,A] using pow_le_pow_left₀ pos le 2
  have integral := FiniteGaussianRoot.listOrdered u.mean u.mono d _ _ dom
  apply integral.trans
  rw [vectorScale]
  simp_rw [vectorSum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  have bound := sum_le_sum (fun v hv => sum_le_sum (price v hv))
  apply bound.trans_eq
  have one (v : ℕ×ℕ) (hv : v∈S) : (∑v'∈S,if v=v' then (1:ℝ) else 0)=1 := by
    rw [sum_eq_single v]
    · simp
    · intro b _ hb; simp only [if_neg (Ne.symm hb)]
    · exact fun ex => (ex hv).elim
  simp only [sum_add_distrib]
  have diagonal : (∑v∈S,∑v'∈S,if v=v' then (1:ℝ) else 0)=(S.card:ℝ) := by
    calc
      _ = ∑_v∈S,(1:ℝ) := sum_congr rfl one
      _ = _ := by simp
  rw [diagonal]
  simp only [sum_const,nsmul_eq_mul]
  ring

private theorem linearCard (c m : ℝ) (mp : 0<m) : c≤m+c^2/(4*m) := by
  have h : c-m≤c^2/(4*m) := (le_div_iff₀ (by positivity : 0<4*m)).mpr
    (by nlinarith only [sq_nonneg (c-2*m)])
  linarith only [h]

/-- The same tape supplies every slope. A Young inequality charges the
diagonal by the integrated rational second moment, with no local lower bound. -/
theorem finiteWeightedEnvironment (u : Sampler) (d q y z M V P : ℕ) [Fact q.Prime]
    (env : 0<envSize M) (f : ℕ→ℕ→FieldIncidences.Form d)
    {a B m : ℝ} (B0 : 0≤B) (mp : 0<m)
    (w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ)
    (wcap : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,∀v∈sourcePoints q y M V P Q r s,
      ∀xs,0≤w Q r s v xs ∧ w Q r s v xs≤a)
    (off : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q, admissible q Q r s →
      ∀v∈sourcePoints q y M V P Q r s,∀v'∈sourcePoints q y M V P Q r s,v≠v' →
      SamplerTransfer.vector u.mean d
        (fun xs => sourcePointTest q z Q r (f Q r) s v xs*sourcePointTest q z Q r (f Q r) s v' xs)≤B/q) :
    sourceCoefficientEnergy u q y z M V P f w≤
      a^2*((q:ℝ)*m+((q:ℝ)/(4*m)+B)*sourceSquareMean q y M V P) := by
  let G (Q r : ℕ) (s : ZMod q) :=
    m+(1/(4*m)+B/(q:ℝ))*(sourceCount q y M V P Q r s:ℝ)^2
  let H (Q r : ℕ) := ∑s : ZMod q, if admissible q Q r s then G Q r s else 0
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have weighted : sourceCoefficientEnergy u q y z M V P f w≤originalMean M (fun Q r => a^2*H Q r) := by
    unfold sourceCoefficientEnergy
    apply originalMono
    intro Q hQ r hr
    rw [vectorSum]
    dsimp only [H]
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    by_cases h : admissible q Q r s
    · simp only [if_pos h]
      apply (finiteWeightedLocal u (f Q r) s (sourcePoints q y M V P Q r s) B0 _ (wcap Q hQ r hr s)
        (off Q hQ r hr s h)).trans
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
      dsimp only [G,sourceCount]
      have young := linearCard ((sourcePoints q y M V P Q r s).card:ℝ) m mp
      rw [add_mul,show 1/(4*m)*((sourcePoints q y M V P Q r s).card:ℝ)^2=
        ((sourcePoints q y M V P Q r s).card:ℝ)^2/(4*m) by rw [div_mul_eq_mul_div,one_mul]]
      linarith only [young]
    · simp only [if_neg h,vectorConst,mul_zero,le_refl]
  let L : ℝ := ∑Q∈fieldPrimes M,((allowedLabels q M Q).card:ℝ)
  let T : ℝ := ∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(sourceCount q y M V P Q t.1 t.2:ℝ)^2
  have integral :
      originalMean M (fun Q r => a^2*H Q r)=
        a^2*((L/envSize M)*m+((q:ℝ)/(4*m)+B)*sourceSquareMean q y M V P) := by
    rw [originalScale]
    have sums : (∑Q∈fieldPrimes M,∑r∈offsets M,H Q r)=
        L*m+(1/(4*m)+B/(q:ℝ))*T := by
      dsimp only [H]
      simp_rw [sumAllowed]
      simp only [G,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul,L,T]
    unfold originalMean sourceSquareMean
    rw [sums]
    change a^2*((L*m+(1/(4*m)+B/(q:ℝ))*T)/envSize M)=
      a^2*(L/envSize M*m+(q/(4*m)+B)*(T/(envSize M*q)))
    field_simp [env.ne',qp.ne',mp.ne'] <;> ring
  rw [integral] at weighted
  have cap : L/envSize M≤q := (div_le_iff₀ env).mpr (by
    rw [mul_comm];exact numberAdmissible)
  exact weighted.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right cap mp.le) _) (sq_nonneg a))

/-- Centered digits and their binary correction on every original
prime/offset draw, using one prescribed binary polynomial. -/
structure BaseFamily (N n M : ℕ) (F : Polynomial (ZMod 2)) where
  c : ℕ→ℕ→ℕ→ℤ
  e : ℕ→ℕ→ℕ→ℤ
  valid : ∀Q∈fieldPrimes M,∀r∈offsets M,
    FifthBaseCenter.homogeneous (c Q r) (n+2) (r:ℤ) (Q:ℤ)=N ∧
    (∀ j : ℕ,0<j → j≤n+2 → |(c Q r j:ℝ)|≤(Q:ℝ)/2) ∧
    (∀ j,0≤e Q r j ∧ e Q r j≤1) ∧
    FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (c Q r) (e Q r)) (r,Q)=N ∧
    baseForm 2 (FifthSourcePairCase.fixed n Q r (c Q r) (e Q r))=F

def BaseFamily.form {N n M : ℕ} {F : Polynomial (ZMod 2)} (b : BaseFamily N n M F)
    (Q r : ℕ) : FieldIncidences.Form (n+2) :=
  FifthSourcePairCase.fixed n Q r (b.c Q r) (b.e Q r)

theorem centeredFamily (N n M : ℕ) (large : 4≤M) (odd : Odd N)
    (F : Polynomial (ZMod 2)) (fi : Irreducible F) (degree : F.natDegree=n+2) :
    Nonempty (BaseFamily N n M F) := by
  have produce (Q r : ℕ) : ∃ c e : ℕ→ℤ, Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
      (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧
      (∀ j,0≤e j ∧ e j≤1) ∧
      FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r c e) (r,Q)=N ∧
      baseForm 2 (FifthSourcePairCase.fixed n Q r c e)=F := by
    by_cases hQ : Q∈fieldPrimes M
    · by_cases hr : r∈offsets M
      · have p := fieldPrimeData hQ
        letI : Fact Q.Prime := ⟨p.1⟩
        have lo : 2<Q := by omega
        have hrp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
        obtain ⟨c,e,h⟩ := FifthOwnSeparated.baseForBinary n Q r N hrp (offsetLt hQ hr)
          (p.1.odd_of_ne_two lo.ne') odd F fi degree
        exact ⟨c,e,fun _ _ => h⟩
      · exact ⟨0,0,fun _ h => (hr h).elim⟩
    · exact ⟨0,0,fun h _ => (hQ h).elim⟩
  choose c e h using produce
  exact ⟨⟨c,e,fun Q hQ r hr => h Q r hQ hr⟩⟩

/-- The original dyadic rounder and proposal count, expressed in the
coefficient sampler used by the marked incidence code. -/
def originalSampler (N : ℕ) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) : Sampler := by
  let j := N.size
  let σ := ShortScorePhysicalWidth.sigma N
  have bound := DyadicCoefficientDraw.proposal_bounds sp ((by decide : 0<64).trans_le large)
  exact ⟨j,σ,(fun a => (DyadicCoefficientDraw.weight σ j a:ℝ)),DyadicCoefficientDraw.proposalSize σ j,large,
    by exact_mod_cast bound.1,by exact_mod_cast bound.2,(fun a ha => (DyadicCoefficientDraw.weights sp ha).1),
    (fun a ha => (DyadicCoefficientDraw.weights sp ha).2)⟩

theorem originalSamplerTape (N : ℕ) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (d : ℕ) (f : List (Option ℤ)→ℝ) :
    SamplerTransfer.vector (originalSampler N large sp).mean d f=
      DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size d f := by
  rfl

/-- Positive incidence energy on the entire original field draw. The
arithmetic comparisons are explicit scalar inequalities in the pooled
rational population. No ideal one-point law or conditional mean enters. -/
theorem fifthWeightedCountOfUnits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (n q y P : ℕ) [Fact q.Prime],
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      4≤M → 0<envSize M → y≤P → V≤P → 2*P≤3*M/4 →
      2<q → q≤V/2 →
      (∀Q∈fieldPrimes M,sourceAllowance C q M V P Q≤sourceReference q y M V P) →
      let m := sourceReference q y M V P
      let c := exp 1*FifthSourcePositiveRows.boxDensity N q
      0<m →
      sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q)≤m^2 →
      (q:ℝ)≤m*c^2 → (q:ℝ)*exp (-((N.size:ℝ)^10))≤c^2 →
      ∀(F : Polynomial (ZMod 2)),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n M F),
      (∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,∀v∈sourcePoints q y M V P Q r s,
        IsCoprime (FieldIncidences.evaluation (base.form Q r) v) (FifthSourceUnit.step Q r v)) →
      ∀(a L : ℝ),0≤a → 0≤c → a*(m*c)≤L/q →
      ∀(w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ),
      (∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,∀v∈sourcePoints q y M V P Q r s,
        ∀xs,0≤w Q r s v xs ∧ w Q r s v xs≤a) →
      ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      sourceCoefficientEnergy (originalSampler N large sp) q y (childY N) M V P base.form w≤
        (66+624*(N.size:ℝ)^30760)*(L/q)^2 := by
  obtain ⟨C,C0,rational⟩ := pooledSecondMoment grh
  refine ⟨C,C0,?_⟩
  filter_upwards [FifthSourcePositiveRows.finiteMarkedPairOfUnits rh grh 1 zero_lt_one,FifthOwnSeparated.coefficientPrices] with N pair prices
  intro n q y P _ degree M V m4 env yp vp pM q2 qv allowance m c mp residual
    diag finite F monic irr deg base units a L a0 c0 budget w wcap large sp
  let u := originalSampler N large sp
  have su : u.σ=ShortScorePhysicalWidth.sigma N := rfl
  have qprime : q.Prime := Fact.out
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr qprime.pos
  have dj : n+2≤u.j := by change n+2≤N.size; have := prices.2.1; omega
  let K := (N.size:ℝ)^30760
  have K0 : 0≤K := pow_nonneg (Nat.cast_nonneg _) _
  let β := (12*K+1)*c^2
  have β0 : 0≤β := mul_nonneg (add_nonneg (mul_nonneg (by norm_num) K0) zero_le_one) (sq_nonneg c)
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
        q2 qv hQ hr (by rw [←degree];exact anchor) (by rw [←degree];exact digits) bits eval fI fM fD
        s hs v w' hv hw different (units Q hQ r hr s v hv) (units Q hQ r hr s w' hw) u su dj
    have err : exp (-((N.size:ℝ)^10))≤c^2/q := (le_div_iff₀ qp).mpr (by rw [mul_comm];exact finite)
    apply one.trans
    have paid : 12*(K*c^2)/q+exp (-((N.size:ℝ)^10))≤β/q := by
      apply (add_le_add_right err _).trans_eq
      dsimp only [β]
      ring
    exact paid
  have whole := finiteWeightedEnvironment u (n+2) q y (childY N) M V P env base.form β0 mp w wcap off
  have mr : sourceSquareMean q y M V P≤52*m^2 := by
    have raw := rational q y M V P m4 env yp qv vp pM allowance
    change sourceSquareMean q y M V P≤50*m^2+
      2*sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q) at raw
    rw [mul_div_assoc (2:ℝ)] at raw
    linarith only [raw,residual]
  have price : (q:ℝ)*m+(q/(4*m)+β)*sourceSquareMean q y M V P≤(66+624*K)*(m*c)^2 := by
    have h := mul_le_mul_of_nonneg_left mr (add_nonneg (div_nonneg qp.le (by positivity : 0≤4*m)) β0)
    have d := mul_le_mul_of_nonneg_right diag mp.le
    have algebra : (q/(4*m)+β)*(52*m^2)=13*q*m+52*β*m^2 := by field_simp [mp.ne'] <;> ring
    rw [algebra] at h
    calc
      _ ≤ (q:ℝ)*m+(13*q*m+52*β*m^2) := add_le_add_right h _
      _ = 14*(q*m)+52*β*m^2 := by ring
      _ ≤ 14*(m*c^2*m)+52*β*m^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left d (by norm_num)) _
      _ = _ := by dsimp only [β]; ring
  have affine := whole.trans (mul_le_mul_of_nonneg_left price (sq_nonneg a))
  rw [show a^2*((66+624*K)*(m*c)^2)=(66+624*K)*(a*(m*c))^2 by ring] at affine
  exact affine.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg a0 (mul_nonneg mp.le c0)) budget 2)
    (add_nonneg (by norm_num) (mul_nonneg (by norm_num) K0)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem fifthWeightedCount (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (n q y P A B : ℕ) [Fact q.Prime],
      n+2=mainDegree N → A.Prime → B.Prime → N=A*B →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      4≤M → 0<envSize M → y≤P → V≤P → 2*P≤3*M/4 →
      M*V<8*A → M*V<8*B → V≤3*M/4 →
      2<q → q≤V/2 →
      (∀Q∈fieldPrimes M,sourceAllowance C q M V P Q≤sourceReference q y M V P) →
      let m := sourceReference q y M V P
      let c := exp 1*FifthSourcePositiveRows.boxDensity N q
      0<m →
      sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q)≤m^2 →
      (q:ℝ)≤m*c^2 → (q:ℝ)*exp (-((N.size:ℝ)^10))≤c^2 →
      ∀(F : Polynomial (ZMod 2)),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n M F) (a L : ℝ),0≤a → 0≤c → a*(m*c)≤L/q →
      ∀(w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ),
      (∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q,∀v∈sourcePoints q y M V P Q r s,
        ∀xs,0≤w Q r s v xs ∧ w Q r s v xs≤a) →
      ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      sourceCoefficientEnergy (originalSampler N large sp) q y (childY N) M V P base.form w≤
        (66+624*(N.size:ℝ)^30760)*(L/q)^2 := by
  obtain ⟨C,C0,U⟩ := fifthWeightedCountOfUnits rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [U] with N U
  intro n q y P A B _ degree ap bp shape M V m4 env yp vp pM ca cb vc q2 qv allow m c mp residual
    diag finite F monic irr fd base
  apply U n q y P degree m4 env yp vp pM q2 qv allow mp residual diag finite F monic irr fd base
  intro Q hQ r hr s v hv
  with_reducible
    have prim := (@sourcePointGeometry q y M V P Q r s hQ hr v hv).2.2.1
  obtain ⟨_,_,_,anchor,binary⟩ := base.valid Q hQ r hr
  change baseForm 2 (base.form Q r)=F at binary
  change FieldIncidences.evaluation (base.form Q r) (r,Q)=N at anchor
  with_reducible
    simpa only [FifthSourceUnit.step] using (@FifthSourceIdealPair.sourceBaseUnit (n+2) q y M V P Q r A B ap bp ca cb vc hQ hr s v hv
      (base.form Q r) (shape ▸ anchor)
      (FifthSourceUnit.binaryParity (base.form Q r) v prim (by omega)
        (binary.symm ▸ irr) (binary.symm ▸ monic) (binary.symm ▸ fd))).neg_right

/-- The root mark includes actual sampler completion. All predicates later
tested by the public search can use the same coefficient tape. -/
def marked {d q : ℕ} (Q r : ℕ) (f : FieldIncidences.Form d) (s : ZMod q)
    (xs : List (Option ℤ)) : Prop :=
  admissible q Q r s ∧ none∉xs ∧ FieldIncidences.isRoot (sampledForm Q r f xs) q s.val

def markedMean (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ) (f : ℕ→ℕ→FieldIncidences.Form d)
    (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) : ℝ :=
  originalMean M (fun Q r => SamplerTransfer.vector u.mean d
    (fun xs => ∑s : ZMod q,if marked Q r (f Q r) s xs then F Q r s xs else 0))

def sourceLoad {d q : ℕ} [NeZero q] (y z M V P : ℕ) (f : ℕ→ℕ→FieldIncidences.Form d)
    (w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ)
    (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  ∑v∈sourcePoints q y M V P Q r s,w Q r s v xs*sourcePointTest q z Q r (f Q r) s v xs

theorem sourceLoadOnMark (u : Sampler) {d q : ℕ} [Fact q.Prime] (y z M V P : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d)
    (w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ) :
    markedMean u M f (fun Q r s xs => (sourceLoad y z M V P f w Q r s xs)^2)=
      sourceCoefficientEnergy u q y z M V P f w := by
  unfold markedMean sourceCoefficientEnergy
  have point (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
      (if marked Q r (f Q r) s xs then (sourceLoad y z M V P f w Q r s xs)^2 else 0)=
        if admissible q Q r s then
          (∑v∈sourcePoints q y M V P Q r s,w Q r s v xs*sourcePointTest q z Q r (f Q r) s v xs)^2 else 0 := by
    by_cases h : admissible q Q r s
    · rw [if_pos h]
      by_cases root : marked Q r (f Q r) s xs
      · simp only [if_pos root,sourceLoad]
      · have empty (v : ℕ×ℕ) : sourcePointTest q z Q r (f Q r) s v xs=0 := by
          dsimp only [sourcePointTest]
          split
          · rename_i yes
            exact (root ⟨h,yes.1,yes.2.1⟩).elim
          · rfl
        simp only [if_neg root,empty,mul_zero,sum_const_zero,zero_pow (by decide : (2:ℕ)≠0)]
    · have none : ¬marked Q r (f Q r) s xs := fun mr => h mr.1
      rw [if_neg h,if_neg none]
  simp_rw [point]

private theorem markedMono (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ) (f : ℕ→ℕ→FieldIncidences.Form d)
    (F G : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (bound : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s xs,marked Q r (f Q r) s xs → F Q r s xs≤G Q r s xs) :
    markedMean u M f F≤markedMean u M f G := by
  unfold markedMean
  apply originalMono
  intro Q hQ r hr
  apply FiniteGaussianRoot.listOrdered u.mean u.mono d
  intro xs
  apply sum_le_sum
  intro s _
  by_cases mk : marked Q r (f Q r) s xs
  · simpa only [if_pos mk] using bound Q hQ r hr s xs mk
  · simp only [if_neg mk,le_refl]

private theorem markedScale (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d) (c : ℝ) (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    markedMean u M f (fun Q r s xs => c*F Q r s xs)=c*markedMean u M f F := by
  unfold markedMean
  rw [←originalScale]
  congr 1
  funext Q r
  rw [←vectorScale]
  congr 1
  funext xs
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  split <;> simp_all only [if_true,if_false,mul_zero]

private theorem vectorAdd (u : Sampler) (d : ℕ) (F G : List (Option ℤ)→ℝ) :
    SamplerTransfer.vector u.mean d (fun xs => F xs+G xs)=
      SamplerTransfer.vector u.mean d F+SamplerTransfer.vector u.mean d G := by
  induction d generalizing F G with
  | zero => rfl
  | succ d ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => F (z::xs)+G (z::xs)))=_
    simp_rw [ih]
    exact FifthWindowCase.drawAdd _ _ _ _ _ _

private theorem markedAdd (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d) (F G : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    markedMean u M f (fun Q r s xs => F Q r s xs+G Q r s xs)=markedMean u M f F+markedMean u M f G := by
  have inside (Q r : ℕ) (xs : List (Option ℤ)) :
      (∑s : ZMod q,if marked Q r (f Q r) s xs then F Q r s xs+G Q r s xs else 0)=
        (∑s : ZMod q,if marked Q r (f Q r) s xs then F Q r s xs else 0)+
        (∑s : ZMod q,if marked Q r (f Q r) s xs then G Q r s xs else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro s _
    split <;> simp_all only [if_true,if_false,zero_add]
  unfold markedMean
  simp_rw [inside,vectorAdd]
  unfold originalMean
  simp only [sum_add_distrib,add_div]

/-- An arbitrary subsequent public failure is debited on the original
root-marked tape, without any posterior distribution for the chosen slope. -/
theorem publicDebitYoung (u : Sampler) {d q : ℕ} [Fact q.Prime] (y z M V P : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d)
    (w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ)
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) {t : ℝ} (tp : 0<t) :
    markedMean u M f (fun Q r s xs => if bad Q r s xs then sourceLoad y z M V P f w Q r s xs else 0)≤
      t*markedMean u M f (fun Q r s xs => if bad Q r s xs then 1 else 0)+
        sourceCoefficientEnergy u q y z M V P f w/(4*t) := by
  have cmp := markedMono u M f (fun Q r s xs => if bad Q r s xs then sourceLoad y z M V P f w Q r s xs else 0)
    (fun Q r s xs => t*(if bad Q r s xs then 1 else 0)+(1/(4*t))*(sourceLoad y z M V P f w Q r s xs)^2)
    (by
      intro Q _ r _ s xs _
      by_cases h : bad Q r s xs
      · simp only [if_pos h,mul_one,div_mul_eq_mul_div,one_mul]
        exact linearCard _ _ tp
      · simp only [if_neg h,mul_zero,zero_add]
        exact mul_nonneg (div_nonneg zero_le_one (by positivity)) (sq_nonneg _))
  rw [markedAdd,markedScale,markedScale,sourceLoadOnMark,div_mul_eq_mul_div,one_mul] at cmp
  exact cmp

private theorem drawExpand (S : Finset ℤ) (w : ℤ→ℝ) (M : ℝ) (k : ℕ) (f : Option ℤ→ℝ) :
    let rate := (∑z∈S,w z)/M
    SamplerTransfer.draw S w M k f=
      BoundedGaussian.trial rate (1/M) 0 k*(∑z∈S,w z*f (some z))+
        (1-rate)^k*f none := by
  intro rate
  unfold SamplerTransfer.draw
  induction k with
  | zero => simp [BoundedGaussian.trial]
  | succ k ih =>
    rw [BoundedGaussian.trial,BoundedGaussian.trial,ih,pow_succ]
    change (∑z∈S,w z*f (some z))/M+(1-rate)*
      (BoundedGaussian.trial rate (1/M) 0 k*(∑z∈S,w z*f (some z))+(1-rate)^k*f none)=_
    ring

private theorem drawCommute (S : Finset ℤ) (w : ℤ→ℝ) (M : ℝ) (k : ℕ) (F : Option ℤ→Option ℤ→ℝ) :
    SamplerTransfer.draw S w M k (fun a => SamplerTransfer.draw S w M k (F a))=
      SamplerTransfer.draw S w M k (fun b => SamplerTransfer.draw S w M k (fun a => F a b)) := by
  let rate := (∑z∈S,w z)/M
  let p := BoundedGaussian.trial rate (1/M) 0 k
  let t := (1-rate)^k
  have turn (G : Option ℤ→Option ℤ→ℝ) :
      SamplerTransfer.draw S w M k (fun a => SamplerTransfer.draw S w M k (G a))=
        p*p*(∑a∈S,∑b∈S,w a*w b*G (some a) (some b))+
        p*t*(∑a∈S,w a*G (some a) none)+
        t*p*(∑b∈S,w b*G none (some b))+t*t*G none none := by
    have eq (f : Option ℤ→ℝ) : SamplerTransfer.draw S w M k f=
        p*(∑z∈S,w z*f (some z))+t*f none := drawExpand S w M k f
    simp_rw [eq]
    have collected (c : ℝ) (g : ℤ→ℝ) :
        (∑ a∈S,w a*(c*g a))=c*(∑a∈S,w a*g a) := by
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    simp only [mul_add,sum_add_distrib,collected]
    have full : (∑ a∈S,w a*(∑ b∈S,w b*G (some a) (some b)))=
        ∑a∈S,∑b∈S,w a*w b*G (some a) (some b) := by
      simp only [mul_sum,mul_assoc]
    rw [full]
    ring
  rw [turn F,turn (fun a b => F b a)]
  have mult : (∑a∈S,∑b∈S,w a*w b*F (some a) (some b))=
      ∑b∈S,∑a∈S,w b*w a*F (some a) (some b) := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [mult]
  ring

theorem firstCoordinateLast (u : Sampler) (d : ℕ) (F : Option ℤ→List (Option ℤ)→ℝ) :
    u.mean (fun z => SamplerTransfer.vector u.mean d (F z))=
      SamplerTransfer.vector u.mean d (fun xs => u.mean (fun z => F z xs)) := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    change u.mean (fun z => u.mean (fun x => SamplerTransfer.vector u.mean d (fun xs => F z (x::xs))))=
      u.mean (fun x => SamplerTransfer.vector u.mean d (fun xs => u.mean (fun z => F z (x::xs))))
    have swap := drawCommute (FiniteGaussianCost.points u.σ u.j) u.w u.M (u.j^24)
      (fun z x => SamplerTransfer.vector u.mean d (fun xs => F z (x::xs)))
    change u.mean (fun z => u.mean (fun x => SamplerTransfer.vector u.mean d (fun xs => F z (x::xs))))=_
      at swap
    rw [swap]
    congr 1
    funext x
    exact ih (fun z xs => F z (x::xs))

def modularValue {d q : ℕ} (s : ZMod q) (f : FieldIncidences.Form d) : ZMod q :=
  ∑i : Fin (d+1),(f i:ZMod q)*s^(i:ℕ)

private theorem headValue {n q Q r : ℕ} (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (z : ℤ) (xs : List (Option ℤ)) :
    modularValue s (sampledForm Q r f (some z::xs)) =
      modularValue s (sampledForm Q r f (none::xs))+2*((Q:ZMod q)*s-r)*(z:ZMod q) := by
  have head (a : Option ℤ) : drawCoordinate (a::xs) 0=a.getD 0 := by cases a <;> rfl
  have tail (a : Option ℤ) (i : ℕ) :
      drawCoordinate (a::xs) (i+1)=drawCoordinate xs i := rfl
  let G (a : Option ℤ) (i : Fin (n+2+1)) : ZMod q :=
    (sampledForm Q r f (a::xs) i:ZMod q)*s^(i:ℕ)
  have rem (i : Fin (n+1)) : G (some z) i.succ.succ=G none i.succ.succ := by
    dsimp only [G,sampledForm,Fin.val_succ]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,tail]
  have h0 : G (some z) 0-G none 0=-(2*(r:ZMod q)*(z:ZMod q)) := by
    dsimp only [G,sampledForm,Fin.val_zero]
    simp only [if_true,head,Option.getD,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,pow_zero,mul_one]
    push_cast
    ring
  have h1 : G (some z) (Fin.succ 0)-G none (Fin.succ 0)=2*(Q:ZMod q)*s*(z:ZMod q) := by
    dsimp only [G,sampledForm,Fin.val_succ,Fin.val_zero]
    simp only [zero_add,one_ne_zero,if_false,Nat.reduceSub,head,tail,Option.getD,Int.cast_add,Int.cast_mul,
      Int.cast_sub,Int.cast_natCast,pow_one]
    push_cast
    ring
  have diff : (∑i : Fin (n+2+1),(G (some z) i-G none i))=2*((Q:ZMod q)*s-r)*(z:ZMod q) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,h0,h1]
    simp only [rem,sub_self,sum_const_zero,add_zero]
    ring
  rw [sum_sub_distrib] at diff
  exact (sub_eq_iff_eq_add.mp diff).trans (add_comm _ _)

theorem actualRootCap (u : Sampler) {n q Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (wide : q≤u.σ) (small : (q:ℝ)≤exp ((u.j:ℝ)^2)) (s : ZMod q) :
    SamplerTransfer.vector u.mean (n+2) (fun xs => if marked Q r f s xs then 1 else 0)≤6/(q:ℝ) := by
  let E (z : Option ℤ) (xs : List (Option ℤ)) : ℝ := if marked Q r f s (z::xs) then 1 else 0
  change u.mean (fun z => SamplerTransfer.vector u.mean (n+1) (E z))≤_
  rw [firstCoordinateLast]
  apply (FiniteGaussianRoot.listOrdered u.mean u.mono (n+1) _ (fun _ => 6/(q:ℝ)) _).trans_eq
    (vectorConst u _ _)
  intro xs
  by_cases h : admissible q Q r s
  · let A : ZMod q := 2*((Q:ZMod q)*s-r)
    have qOdd : (2:ZMod q)≠0 := fun h => (not_le.mpr q2)
      (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp h))
    have A0 : A≠0 := mul_ne_zero qOdd (sub_ne_zero.mpr (Ne.symm h))
    let t : ZMod q := -modularValue s (sampledForm Q r f (none::xs))/A
    have hit (z : Option ℤ) : E z xs≤FifthWindowCase.hit t z := by
      cases z with
      | none => simp [E,marked,FifthWindowCase.hit]
      | some z =>
        by_cases mk : marked Q r f s (some z::xs)
        · have yes := mk.2.2
          change modularValue (s.val:ZMod q) (sampledForm Q r f (some z::xs))=0 at yes
          rw [ZMod.natCast_zmod_val,headValue] at yes
          change modularValue s (sampledForm Q r f (none::xs))+A*(z:ZMod q)=0 at yes
          have residue : (z:ZMod q)=t := by
            symm
            apply (div_eq_iff A0).2
            rw [mul_comm]
            linear_combination -yes
          simp only [E,if_pos mk,FifthWindowCase.hit,if_pos residue,le_refl]
        · simp only [E,if_neg mk]
          exact (FifthWindowCase.isTest t _).1
    have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
    have bound := FifthWindowCase.boundedCap t u.j u.σ u.large wide small u.w u.M u.capacity u.volume u.positive u.rounded
    have root : u.mean (FifthWindowCase.hit t)≤6/(q:ℝ) := (le_div_iff₀ qp).mpr (by rw [mul_comm]; exact bound)
    exact (u.mono _ _ hit).trans root
  · have eq : (fun z => E z xs)=(fun _ => (0:ℝ)) := by
      funext z
      simp only [E,if_neg (fun mr : marked Q r f s (z::xs) => h mr.1)]
    rw [eq,Sampler.mean,drawConst]
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)

/-- The original marked mass of any rational-only failure is at most six
times its uniform rational probability. The root normalizer is not
introduced or divided out. -/
theorem rationalFailureMass (u : Sampler) {n q : ℕ} [Fact q.Prime] (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (q2 : 2<q) (wide : q≤u.σ)
    (small : (q:ℝ)≤exp ((u.j:ℝ)^2))
    (bad : ℕ→ℕ→ZMod q→Prop) :
    markedMean u M f (fun Q r s _ => if bad Q r s then 1 else 0)≤
      6*(originalMean M (fun Q r => ((univ : Finset (ZMod q)).filter (bad Q r)).card)/(q:ℝ)) := by
  unfold markedMean
  have pay : originalMean M (fun Q r => SamplerTransfer.vector u.mean (n+2)
      (fun xs => ∑s : ZMod q,if marked Q r (f Q r) s xs then (if bad Q r s then 1 else 0) else 0))≤
      originalMean M (fun Q r => 6/(q:ℝ)*(((univ : Finset (ZMod q)).filter (bad Q r)).card:ℝ)) := by
    apply originalMono
    intro Q _ r _
    rw [vectorSum]
    have h : ∀s : ZMod q,
      SamplerTransfer.vector u.mean (n+2)
        (fun xs => if marked Q r (f Q r) s xs then (if bad Q r s then 1 else 0) else 0)≤
        if bad Q r s then 6/(q:ℝ) else 0 := by
      intro s
      by_cases hb : bad Q r s
      · simp only [if_pos hb];exact actualRootCap u (f Q r) q2 wide small s
      · simp only [if_neg hb,ite_self,vectorConst,le_refl]
    calc
      _ ≤ ∑s : ZMod q,if bad Q r s then 6/(q:ℝ) else 0 := sum_le_sum (fun s _ => h s)
      _ = _ := by rw [←sum_filter]; simp [sum_const,mul_comm]
  apply pay.trans_eq
  rw [originalScale]
  ring

theorem deficientRootMass (u : Sampler) {n q : ℕ} [Fact q.Prime] (M y V : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (q2 : 2<q) (wide : q≤u.σ)
    (small : (q:ℝ)≤exp ((u.j:ℝ)^2)) :
    markedMean u M f
      (fun Q r s _ => if deficient q y M V Q r s then 1 else 0)≤6*badProbability q y M V :=
  rationalFailureMass u M f q2 wide small (deficient q y M V)

/-- The original source prime weight, with a public selection reading the
realized field at that incidence. The rational tag is unique. -/
def sourceWeight (q y M V P Q r : ℕ) (τ : ℕ→ℝ)
    (keep : ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop) (v : ℕ×ℕ) (xs : List (Option ℤ)) : ℝ :=
  ∑p∈sourcePrimes P,if FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q y M V p ∧ keep p v xs then
    1/((sourcePrimes P).card*τ p) else 0

theorem sourceWeightValue {q y M V P Q r : ℕ} (yp : y≤P)
    (τ : ℕ→ℝ) (keep : ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop) (v : ℕ×ℕ) (xs : List (Option ℤ))
    {p : ℕ} (hp : p∈sourcePrimes P)
    (tag : FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q y M V p) :
    sourceWeight q y M V P Q r τ keep v xs=if keep p v xs then 1/((sourcePrimes P).card*τ p) else 0 := by
  unfold sourceWeight
  rw [sum_eq_single p]
  · simp only [tag,true_and]
  · intro j hj distinct
    have absent : FifthSourceIdealPair.rationalHeight Q r v∉taggedNumerators q y M V j := by
      intro h
      have sep := taggedDisjoint (q:=q) (M:=M) (V:=V) yp hj hp distinct
      exact Finset.disjoint_left.mp sep h tag
    simp only [absent,false_and,if_false]
  · exact fun no => (no hp).elim

theorem sourceWeightCap {q y M V P Q r : ℕ} (yp : y≤P) {a : ℝ} (a0 : 0≤a) (τ : ℕ→ℝ)
    (τ0 : ∀p∈sourcePrimes P,0<τ p)
    (cap : ∀p∈sourcePrimes P,1/((sourcePrimes P).card*τ p)≤a)
    (keep : ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop) (s : ZMod q) (v : ℕ×ℕ)
    (hv : v∈sourcePoints q y M V P Q r s) (xs : List (Option ℤ)) :
    0≤sourceWeight q y M V P Q r τ keep v xs ∧ sourceWeight q y M V P Q r τ keep v xs≤a := by
  obtain ⟨_,tag,_,_⟩ := mem_filter.mp hv
  have tag' : FifthSourceIdealPair.rationalHeight Q r v∈pooledNumerators q y M V P := by
    simpa only [FifthSourceIdealPair.rationalHeight,PhysicalRationalHistogram.numerator,Nat.div_one] using tag
  obtain ⟨p,hp,tag⟩ := mem_biUnion.mp tag'
  rw [sourceWeightValue yp τ keep v xs hp tag]
  split
  · exact ⟨div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (τ0 p hp).le),cap p hp⟩
  · exact ⟨le_rfl,a0⟩

private theorem optimizeYoung {x μ E : ℝ} (μ0 : 0≤μ) (E0 : 0≤E)
    (each : ∀t : ℝ,0<t → x≤t*μ+E/(4*t)) : x≤sqrt E*sqrt μ := by
  by_contra! gt
  have root0 : 0≤sqrt E*sqrt μ := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have xp : 0<x := root0.trans_lt gt
  by_cases μp : 0<μ
  · let t := x/(2*μ)
    have tp : 0<t := div_pos xp (mul_pos (by norm_num) μp)
    have eq : t*μ+E/(4*t)=x/2+(μ*E)/(2*x) := by
      dsimp only [t]
      field_simp [μp.ne',xp.ne']
      ring
    have big := sq_lt_sq' (by linarith only [xp,root0] : -x<sqrt E*sqrt μ) gt
    rw [mul_pow,sq_sqrt E0,sq_sqrt μ0,mul_comm E μ] at big
    have small : μ*E/(2*x)<x/2 := (div_lt_iff₀ (mul_pos (by norm_num) xp)).mpr (by nlinarith only [big])
    have h := each t tp
    rw [eq] at h
    linarith only [h,small]
  · have μz : μ=0 := le_antisymm (not_lt.mp μp) μ0
    let t := (E+1)/x
    have tp : 0<t := div_pos (add_pos_of_nonneg_of_pos E0 zero_lt_one) xp
    have eq : x*(4*t)=4*(E+1) := by dsimp only [t];field_simp [xp.ne']
    have lt : E/(4*t)<x := (div_lt_iff₀ (mul_pos (by norm_num) tp)).mpr
      (by rw [eq];linarith only [E0])
    have h := each t tp
    rw [μz,mul_zero,zero_add] at h
    exact (not_lt_of_ge h) lt

private theorem markedZero (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ) (f : ℕ→ℕ→FieldIncidences.Form d) :
    markedMean (q:=q) u M f (fun _ _ _ _ => 0)=0 := by
  simp only [markedMean,ite_self,sum_const_zero,vectorConst,originalMean,zero_div]

theorem publicDebit (u : Sampler) {d q : ℕ} [Fact q.Prime] (y z M V P : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d)
    (w : ℕ→ℕ→ZMod q→(ℕ×ℕ)→List (Option ℤ)→ℝ)
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) :
    markedMean u M f (fun Q r s xs => if bad Q r s xs then sourceLoad y z M V P f w Q r s xs else 0)≤
      sqrt (sourceCoefficientEnergy u q y z M V P f w)*
        sqrt (markedMean u M f (fun Q r s xs => if bad Q r s xs then 1 else 0)) := by
  have μ0 : 0≤markedMean u M f (fun Q r s xs => if bad Q r s xs then 1 else 0) := by
    calc
      _ = markedMean (q:=q) u M f (fun _ _ _ _ => 0) := (markedZero u M f).symm
      _ ≤ _ := by
        apply markedMono
        intro Q _ r _ s xs _
        split <;> norm_num
  have E0 : 0≤sourceCoefficientEnergy u q y z M V P f w := by
    rw [←sourceLoadOnMark,←markedZero (q:=q) u M f]
    apply markedMono
    exact fun _ _ _ _ _ _ _ => sq_nonneg _
  exact optimizeYoung μ0 E0 (fun _ tp => publicDebitYoung u y z M V P f w bad tp)

/-- A completed tape has no root at the excluded slope. This uses the
actual homogeneous anchor and does not average over the coefficients. -/
theorem completedRootAdmissible {d q Q r N : ℕ} [Fact q.Prime] (f : FieldIncidences.Form d)
    (Qq : Q.Coprime q) (Nq : ¬q∣N) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (s : ZMod q) (xs : List (Option ℤ)) (len : xs.length=d)
    (root : FieldIncidences.isRoot (sampledForm Q r f xs) q s.val) : admissible q Q r s := by
  intro fail
  have phase : (r:ZMod q)=(Q:ZMod q)*s := fail
  have unit : (Q:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr Qq).ne_zero
  have sl : FieldIncidences.slope q (r,Q)=s.val := by
    unfold FieldIncidences.slope
    dsimp only [Prod.fst,Prod.snd]
    rw [phase,mul_comm (Q:ZMod q) s,mul_assoc,mul_inv_cancel₀ unit,mul_one]
  have dN := (FieldIncidences.rootAtSlope (sampledForm Q r f xs) (r,Q) Qq).mpr (sl.symm ▸ root)
  unfold FieldIncidences.norm at dN
  rw [sampledAnchor f xs len,anchor] at dN
  exact Nq dN

theorem orderedOnMarks (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ) (f : ℕ→ℕ→FieldIncidences.Form d)
    (F G : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (bound : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s xs,marked Q r (f Q r) s xs → F Q r s xs≤G Q r s xs) :
    markedMean u M f F≤markedMean u M f G := markedMono u M f F G bound

theorem scaleOnMarks (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d) (c : ℝ) (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    markedMean u M f (fun Q r s xs => c*F Q r s xs)=c*markedMean u M f F := markedScale u M f c F

theorem addOnMarks (u : Sampler) {d q : ℕ} [NeZero q] (M : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form d)
    (F G : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    markedMean u M f (fun Q r s xs => F Q r s xs+G Q r s xs)=
      markedMean u M f F+markedMean u M f G := markedAdd u M f F G

end FifthIncomingPublic
#print axioms FifthIncomingPublic.fifthWeightedCount
#print axioms FifthIncomingPublic.publicDebitYoung
#print axioms FifthIncomingPublic.publicDebit
#print axioms FifthIncomingPublic.deficientRootMass
