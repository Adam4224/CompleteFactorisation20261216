module

public import FifthIncomingDebit
public import FifthIncomingPooledBudget
public import FifthChildConditionalCount

@[expose] public section

/-! Astra 6.2. Original averaged debit for the actual ordinary first-child failure. -/
noncomputable section
namespace FifthIncomingClosed
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization FifthIncomingDebit FifthIncomingPooledBudget
open scoped Classical Topology BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

def childLow (N n q : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (Q r : ℕ) (s : ZMod q) (a : Fin (n+2)→ℤ) : Prop :=
  let P := childBox q (y N) (M N) (childV N) Q r s
  let Z := FifthChildFieldCount.count N n q Q r (f Q r) P
  let μ := FifthChildRootLaw.conditionalMean N n Q r q (f Q r) s Z
  Z a<μ/2

def bad (C : ℝ) (N n q : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :=
  failure (rationalBad C N q) (childLow N n q f)

def price (N : ℕ) : ℝ := 6*(exp (-FifthOwnRationalPopulation.workScale N/2000000)+
  exp (-FifthOwnRationalPopulation.workScale N/4000000)+exp (-(60*ShortDescent.rate N)))

theorem actualMarkedMass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (n A B : ℕ),n+2=mainDegree N →
      A.Prime → B.Prime → N=A*B → 3*A<2*B → 4*B<7*A →
      ∀q : FifthChildRationalPopulation.Octave N,∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      (by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
          exact markedMean (originalSampler N large sp) (M N) base.form
            (fun Q r s xs => if bad C N n q.val base.form Q r s xs then 1 else 0)≤price N) := by
  obtain ⟨C,C0,marked⟩ := actualFirstChildMass rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [marked,FifthChildConditionalCount.actualWithClose rh grh 1 (by norm_num),balancedInput,FifthOwnSource.prices]
    with N pay conditional balanced ownPrices
  intro n A B degree ap bp shape lower upper q F monic irr fd base large sp
  letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
  have rough := (balanced A B ap bp shape lower upper).2.2
  have h (p : ℕ) (pp : p.Prime) (hp : p≤y N) : ¬p∣N := rough p pp (hp.trans ownPrices.2.1)
  unfold price bad
  apply pay n degree q large sp base.form (childLow N n q.val base.form) _ (exp_pos _).le
  intro Q hQ r hr s hs population close
  obtain ⟨anchor,digits,bits,original,binary⟩ := base.valid Q hQ r hr
  have noDef : ¬FifthChildRationalPopulation.IsDeficient N q.val Q r s := by
    intro deficient
    have z := deficient.2
    change (childCount q.val (y N) (M N) (childV N) Q r s:ℝ)<FifthChildRationalPopulation.m N q.val/2 at z
    rw [childBoxCount hQ hr s hs (y:=y N) (V:=childV N)] at z
    exact not_lt_of_ge population z
  have anchor' : FifthBaseCenter.homogeneous (base.c Q r) (mainDegree N) (r:ℤ) (Q:ℤ)=N := by
    rw [←degree]
    exact anchor
  have digits' (j : ℕ) (jp : 0<j) (jd : j≤mainDegree N) : |(base.c Q r j:ℝ)|≤(Q:ℝ)/2 :=
    digits j jp (degree.symm ▸ jd)
  have bcase : baseForm 2 (base.form Q r)=F := binary
  have i : Irreducible (baseForm 2 (base.form Q r)) := bcase.symm ▸ irr
  have m : (baseForm 2 (base.form Q r)).Monic := bcase.symm ▸ monic
  have d : (baseForm 2 (base.form Q r)).natDegree=n+2 := bcase.symm ▸ fd
  have bound := conditional q n Q r (base.c Q r) (base.e Q r) degree hQ hr h anchor' digits' bits
    original i m d s hs noDef close
  exact bound.2.2.2.2

def weightedLoss (C : ℝ) (N n q P : ℕ) [Fact q.Prime]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (keep : ℕ→ℕ→ZMod q→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop) :=
  let w := fun Q r s => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)
  markedMean (originalSampler N large sp) (M N) f (fun Q r s xs => if bad C N n q f Q r s xs then
    sourceLoad (y N) (childY N) (M N) (V N) P f w Q r s xs else 0)

def rateFactor (N : ℕ) : ℝ := sqrt (66+624*(N.size:ℝ)^30760)*(D N)^(194:ℝ)*sqrt (price N)

theorem actualAveragedDebit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (P n A B : ℕ),PrintedOctave N P → n+2=mainDegree N →
      A.Prime → B.Prime → N=A*B → 3*A<2*B → 4*B<7*A →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ∀q : FifthChildRationalPopulation.Octave N,ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      (∑q : FifthChildRationalPopulation.Octave N,
        by letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
           exact weightedLoss C N n q.val P base.form large sp (keep q))≤2*rateFactor N := by
  obtain ⟨C,C0,mark⟩ := actualMarkedMass rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [mark,actualWeightedEnergy rh grh,geometry] with N mark energy geo
  intro P n A B band degree ap bp shape lo hi F monic irr fd base large sp keep
  have d := zero_lt_one.trans_le geo.1
  have price0 : 0≤rateFactor N := mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg d.le _)) (sqrt_nonneg _)
  let I := FifthChildRationalPopulation.Octave N
  let loss (q : I) : ℝ := by
    letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
    exact weightedLoss C N n q.val P base.form large sp (keep q)
  have one (q : I) : loss q≤rateFactor N*(1/(q.val:ℝ)) := by
    letI : Fact q.val.Prime := ⟨(FifthChildRationalPopulation.octData q).1⟩
    have bound := debitAtRoot large sp base.form (keep q) (bad C N n q.val base.form) (price N)
      (mark n A B degree ap bp shape lo hi q F monic irr fd base large sp)
      (energy P n A B band degree ap bp shape lo hi q F monic irr fd base large sp (keep q))
    have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (Fact.out : q.val.Prime).pos
    rw [abs_of_nonneg (div_nonneg (rpow_nonneg d.le _) q0.le)] at bound
    exact bound.trans_eq (by unfold rateFactor;ring)
  have sum := sum_le_sum (s:=(univ : Finset I)) (fun q _ => one q)
  rw [←mul_sum] at sum
  exact sum.trans ((mul_le_mul_of_nonneg_left (octaveMass (childY N) (Nat.pow_pos (by decide))) price0).trans_eq (mul_comm _ _))

private theorem exponentialRateAt (m : ℕ) : ∀ᶠ N : ℕ in atTop,
    2*(sqrt (66+624*(N.size:ℝ)^m)*(D N)^(194:ℝ)*sqrt (price N))≤exp (-(28*ShortDescent.rate N)) := by
  let A := (66:ℝ)+624*3^m
  have A1 : 1≤A := by dsimp only [A]; linarith only [pow_nonneg (by norm_num : (0:ℝ)≤3) m]
  have A0 := zero_lt_one.trans_le A1
  have rateTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  have workTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<161/300)).comp Dtop
  have priceTop := Dtop.eventually (TiltedLimits.logBudget ((((2*m:ℕ):ℝ)+194)+log A) (by norm_num : (0:ℝ)<13/100))
  filter_upwards [geometry,rateTop.eventually_ge_atTop 10,workTop.eventually_ge_atTop 240000000,
    priceTop,Dtop.eventually_ge_atTop (exp 1),eventually_gt_atTop (0:ℕ)] with N geo rate work polynomial alarge np
  let W := FifthOwnRationalPopulation.workScale N
  let R := ShortDescent.rate N
  let K := (66:ℝ)+624*(N.size:ℝ)^m
  have dp := zero_lt_one.trans_le geo.1
  have Rp : 0<R := rpow_pos_of_pos dp _
  have identity : W=(D N)^(161/300:ℝ)*R*lam N := by
    dsimp only [W,R,FifthOwnRationalPopulation.workScale,FifthOwnRationalPopulation.rootScale,H,ShortDescent.rate]
    rw [←mul_assoc,←rpow_add dp,←rpow_add dp]
    norm_num
  have RW : 240000000*R≤W := by
    rw [identity]
    exact (mul_le_mul_of_nonneg_right work Rp.le).trans (le_mul_of_one_le_right
      (mul_nonneg (rpow_nonneg dp.le _) Rp.le) geo.2.1)
  have priceBound : price N≤18*exp (-(60*R)) := by
    have x : exp (-W/2000000)≤exp (-(60*R)) := exp_le_exp.mpr (by linarith only [RW,Rp])
    have z : exp (-W/4000000)≤exp (-(60*R)) := exp_le_exp.mpr (by linarith only [RW])
    unfold price
    linarith only [x,z]
  have sqPrice : sqrt (price N)≤(5:ℝ)*exp (-(30*R)) := by
    have x := sqrt_le_sqrt priceBound
    rw [sqrt_mul (by norm_num : (0:ℝ)≤18),show exp (-(60*R))=(exp (-(30*R)))^2 by
      rw [pow_two,←exp_add];congr 1;ring,sqrt_sq_eq_abs,abs_of_pos (exp_pos _)] at x
    exact x.trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (exp_pos _).le)
  have j0 : 0≤(N.size:ℝ) := Nat.cast_nonneg _
  have bit := logSize np
  have logN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have bits : (N.size:ℝ)≤3*(D N)^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left geo.2.2.2.2 dp.le,one_le_pow₀ (n := 2) geo.1]
  have bitPow : (N.size:ℝ)^m≤(3:ℝ)^m*(D N)^(2*m) := by
    have h := pow_le_pow_left₀ j0 bits m
    rwa [mul_pow,←pow_mul] at h
  have aCov : K≤A*(D N)^((2*m:ℕ):ℝ) := by
    have x : 1≤(D N)^(2*m) := one_le_pow₀ (n := _) geo.1
    have h := add_le_add (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ)≤66))
      (mul_le_mul_of_nonneg_left bitPow (by norm_num : (0:ℝ)≤624))
    rw [mul_one,show 66*D N^(2*m)+624*(3^m*D N^(2*m))=A*(D N)^(2*m) by dsimp only [A];ring] at h
    have exactPower : (D N)^((2*m:ℕ):ℝ)=(D N)^(2*m) := by exact rpow_natCast (D N) (2*m)
    rwa [exactPower]
  have K1 : 1≤K := by dsimp only [K]; linarith only [pow_nonneg j0 m]
  have sqrtK : sqrt K≤K := sqrt_le_iff.mpr ⟨zero_le_one.trans K1,le_self_pow₀ K1 (by decide : (2:ℕ)≠0)⟩
  have Dlog : 1≤log (D N) := by
    rw [←log_exp (1:ℝ)]
    exact log_le_log (exp_pos _) alarge
  have poly : A*(D N)^((((2*m:ℕ):ℝ)+194):ℝ)≤exp R := by
    apply (log_le_log_iff (mul_pos A0 (rpow_pos_of_pos dp _)) (exp_pos _)).mp
    rw [log_mul A0.ne' (rpow_pos_of_pos dp _).ne',log_rpow dp,log_exp]
    have a := mul_le_mul_of_nonneg_left Dlog (log_nonneg A1)
    rw [mul_one] at a
    calc
      _ ≤ log A*log (D N)+(((2*m:ℕ):ℝ)+194)*log (D N) := add_le_add_left a _
      _ = ((((2*m:ℕ):ℝ)+194)+log A)*log (D N) := by ring
      _ ≤ _ := polynomial
  have product : sqrt K*(D N)^(194:ℝ)≤exp R := by
    have p := mul_le_mul_of_nonneg_right (sqrtK.trans aCov) (rpow_nonneg dp.le (194:ℝ))
    rw [mul_assoc,←rpow_add dp] at p
    exact p.trans poly
  have ten : (10:ℝ)≤exp R := by
    have rate10 : (10:ℝ)≤R := rate
    have x := add_one_le_exp R
    linarith only [x,rate10]
  change 2*(sqrt K*(D N)^(194:ℝ)*sqrt (price N))≤_
  calc
    _ ≤ 2*(exp R*(5*exp (-(30*R)))) := mul_le_mul_of_nonneg_left
      (mul_le_mul product sqPrice (sqrt_nonneg _) (exp_pos _).le) (by norm_num)
    _ = 10*exp R*exp (-(30*R)) := by ring
    _ ≤ exp R*exp R*exp (-(30*R)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ten (exp_pos _).le) (exp_pos _).le
    _ = _ := by rw [←exp_add,←exp_add];congr 1;ring

theorem exponentialRate : ∀ᶠ N : ℕ in atTop, 2*rateFactor N≤exp (-(28*ShortDescent.rate N)) := by
  simpa only [rateFactor] using exponentialRateAt 30760

end FifthIncomingClosed

#print axioms FifthIncomingClosed.actualAveragedDebit
#print axioms FifthIncomingClosed.exponentialRate
