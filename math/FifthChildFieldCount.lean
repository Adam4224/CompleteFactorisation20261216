module

public import FifthChildRootLaw
public import FifthOwnFieldCount
public import FifthChildProxy

@[expose] public section

/-! Astra 6.2. Finite conditional expectation and the concentration
debit for the actual first-child coefficient count. -/
noncomputable section
namespace FifthChildFieldCount
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open FifthChildAlgebra FifthChildProxy
open scoped BigOperators Classical Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def restrict {d : ℕ} (S : Set (Fin d→ℤ)) (u : (Fin d→ℤ)→ℝ) := S.indicator u

private theorem exactMask {d : ℕ} (S : Set (Fin d→ℤ)) (u : (Fin d→ℤ)→ℝ) :
    FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id S) (PhysicalFiniteSampler.read id u)=
      DyadicSearchLaw.completed (restrict S u) := by
  funext xs
  unfold FiniteGaussianRoot.mask PhysicalFiniteSampler.accepts PhysicalFiniteSampler.read DyadicSearchLaw.completed restrict
  simp only [id_eq]
  by_cases C : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
  · by_cases H : PhysicalFiniteSampler.decode d xs∈S
    · rw [if_pos ⟨C,H⟩,if_pos C,Set.indicator_of_mem H]
    · rw [if_neg (fun h => H h.2),if_pos C,Set.indicator_of_notMem H]
  · rw [if_neg (fun h => C h.1),if_neg C]

theorem normalizerEq {d σ j : ℕ} (S : Set (Fin d→ℤ)) :
    DyadicCoefficientDraw.tape σ j d (FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id S) (fun _ => 1))=
      FifthOwnFieldCount.finiteMean σ j d (restrict S (fun _ => 1)) := by
  exact congrArg (DyadicCoefficientDraw.tape σ j d) (exactMask S (fun _ => 1))

def expectation {d σ j : ℕ} (S : Set (Fin d→ℤ)) (u : (Fin d→ℤ)→ℝ) : ℝ :=
  FifthOwnFieldCount.finiteMean σ j d (restrict S u)/FifthOwnFieldCount.finiteMean σ j d (restrict S (fun _ => 1))

theorem expectationEq {N n Q r q : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (u : (Fin (n+2)→ℤ)→ℝ) :
    FifthChildRootLaw.conditionalMean N n Q r q f s u=
      expectation (σ:=ShortScorePhysicalWidth.sigma N) (j:=N.size) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) u := by
  dsimp only [FifthChildRootLaw.conditionalMean,expectation]
  rw [exactMask,normalizerEq]
  rfl

private theorem addExp {d σ j : ℕ} (S : Set (Fin d→ℤ)) (u v : (Fin d→ℤ)→ℝ) :
    expectation (σ:=σ) (j:=j) S (fun a => u a+v a)=expectation (σ:=σ) (j:=j) S u+expectation (σ:=σ) (j:=j) S v := by
  unfold expectation
  rw [show restrict S (fun a => u a+v a)=(fun a => restrict S u a+restrict S v a) from by
    funext a; by_cases m : a∈S <;> simp [restrict,m],FifthOwnFieldCount.meanAdd,add_div]

private theorem scaleExp {d σ j : ℕ} (S : Set (Fin d→ℤ)) (c : ℝ) (u : (Fin d→ℤ)→ℝ) :
    expectation (σ:=σ) (j:=j) S (fun a => c*u a)=c*expectation (σ:=σ) (j:=j) S u := by
  unfold expectation
  rw [show restrict S (fun a => c*u a)=(fun a => c*restrict S u a) from by
    funext a; by_cases m : a∈S <;> simp [restrict,m],FifthOwnFieldCount.meanScale,mul_div_assoc]

private theorem constExp {d σ j : ℕ} (S : Set (Fin d→ℤ))
    (hp : 0<FifthOwnFieldCount.finiteMean σ j d (restrict S (fun _ => 1))) (c : ℝ) :
    expectation (σ:=σ) (j:=j) S (fun _ => c)=c := by
  rw [show (fun _ : Fin d→ℤ => c)=(fun _ => c*1) by funext;ring,scaleExp]
  unfold expectation
  rw [div_self hp.ne',mul_one]

private theorem sumExp {d σ j : ℕ} (S : Set (Fin d→ℤ))
    (hp : 0<FifthOwnFieldCount.finiteMean σ j d (restrict S (fun _ => 1)))
    {ι : Type*} (I : Finset ι) (u : ι→(Fin d→ℤ)→ℝ) :
    expectation (σ:=σ) (j:=j) S (fun a => ∑i∈I,u i a)=∑i∈I,expectation (σ:=σ) (j:=j) S (u i) := by
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using constExp S hp 0
  | @insert i I hi ih => simp only [sum_insert hi,addExp,ih]

private theorem monoExp {d σ j : ℕ} (S : Set (Fin d→ℤ)) (sp : 0<σ) (jp : 0<j)
    (hp : 0<FifthOwnFieldCount.finiteMean σ j d (restrict S (fun _ => 1)))
    (u v : (Fin d→ℤ)→ℝ) (h : ∀a,a∈S → u a≤v a) :
    expectation (σ:=σ) (j:=j) S u≤expectation (σ:=σ) (j:=j) S v := by
  apply div_le_div_of_nonneg_right _ hp.le
  apply FifthOwnFieldCount.meanMono sp jp
  intro a
  by_cases H : a∈S
  · simpa only [restrict,Set.indicator_of_mem H] using h a H
  · simp [restrict,H]

private theorem markov {d σ j : ℕ} (S : Set (Fin d→ℤ)) (sp : 0<σ) (jp : 0<j)
    (hp : 0<FifthOwnFieldCount.finiteMean σ j d (restrict S (fun _ => 1)))
    (u : (Fin d→ℤ)→ℝ) (k : ℝ) (kp : 0<k) (h : ∀a,a∈S → 0≤u a) :
    expectation (σ:=σ) (j:=j) S (fun a => if k≤u a then 1 else 0)≤expectation (σ:=σ) (j:=j) S u/k := by
  have b := monoExp S sp jp hp (fun a => k*(if k≤u a then 1 else 0)) u (fun a ha => by
    change k*(if k≤u a then 1 else 0)≤u a
    split
    · simpa only [mul_one] using ‹k≤u a›
    · simpa only [mul_zero] using h a ha)
  rw [scaleExp] at b
  exact (le_div_iff₀ kp).mpr (by rwa [mul_comm])

/-- The physical divided scalar is the actual norm test, on the
same tape and with the original root restriction. The formula is
defined on every vector, so proxy and score tests share a sampler. -/
def dividedValue {n : ℕ} (q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (c : Fin (n+2)→ℤ) : ℤ :=
  FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed c)) v / (q:ℤ)

def radius (N q Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  ShortScorePhysicalWidth.outer N q (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)

def density (N q Q r : ℕ) (v : ℕ×ℕ) := FifthChildRadial.ρ N ⌊radius N q Q r v⌋₊

theorem scalarChange {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : V<q) (s : ZMod q) (hs : admissible q Q r s)
    {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) (σ : ℝ) (u : ℤ→ℝ) :
    let rt := childRoot f q2 qv hs hv
    FibreWeights.conditioned (CoefficientLaw.raw σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun c => u (dividedValue q Q r f v c))=
    FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2) rt.allowed
      (fun j => u (rt.divide j)) := by
  intro rt
  let t := ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ)
  have observed (c : Fin (n+2)→ℤ) : dividedValue q Q r f v c=rt.divide (t c) := by
    unfold dividedValue ScalarConditioned.Root.divide
    rw [FifthSourceIdealPair.listedObservation]
    rfl
  have event (c : Fin (n+2)→ℤ) : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s ↔ t c∈rt.allowed := by
    let F := sampledForm Q r f (VectorCoefficientLaw.listed c)
    change FieldIncidences.isRoot F q s.val ↔ (q:ℤ)∣rt.F+rt.h*t c
    rw [←childPointSlope qv hv,←FieldIncidences.rootAtSlope F v (childDenominatorUnit qv hv)]
    change q∣(FieldIncidences.evaluation F v).natAbs ↔ _
    rw [←Int.ofNat_dvd_left]
    change ((q:ℤ)∣FieldIncidences.evaluation F v) ↔ _
    rw [FifthSourceIdealPair.listedObservation]
    rfl
  unfold FibreWeights.conditioned
  congr 1
  · apply tsum_congr
    intro c
    by_cases hit : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    · simp only [id_eq,Set.indicator_of_mem hit,Set.indicator_of_mem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∈ rt.allowed from (event c).mp hit),observed,t]
    · simp only [id_eq,Set.indicator_of_notMem hit,Set.indicator_of_notMem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∉ rt.allowed from mt (event c).mpr hit)]
  · apply tsum_congr
    intro c
    by_cases hit : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    · simp only [id_eq,Set.indicator_of_mem hit,Set.indicator_of_mem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∈ rt.allowed from (event c).mp hit)]
    · simp only [id_eq,Set.indicator_of_notMem hit,Set.indicator_of_notMem (show ScalarCoefficientPlane.target n (v.1:ℤ) (v.2:ℤ) c ∉ rt.allowed from mt (event c).mpr hit)]

def pointCount (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : ℝ :=
  ScalarPopulations.ordinary (cutoff N) (dividedValue q Q r f v c).natAbs

def pointProxy (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : ℝ :=
  FifthChildProxy.proxy N (FifthSourceUnit.step Q r v).natAbs (radius N q Q r v) C (dividedValue q Q r f v c).natAbs

def pointResidual (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : ℝ :=
  FifthChildSignedPair.residual N (FifthSourceUnit.step Q r v).natAbs (radius N q Q r v) C (dividedValue q Q r f v c).natAbs

def pointBad (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : Prop :=
  PhysicalScalarException.event (FifthSourceUnit.step Q r v).natAbs (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048)
    (FifthChildProxy.threshold N (radius N q Q r v)) (radius N q Q r v) (dividedValue q Q r f v c)

def proxyCap (N : ℕ) (C : ℝ) := 2*(D N)^(64*(C+2)+1)

theorem pointControl (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀(n q Q r y : ℕ) [Fact q.Prime], n+2=mainDegree N → 2<q → childV N<q → q≤childY N →
    let M := ShortScorePhysicalWidth.fieldM N
    Q∈fieldPrimes M → r∈offsets M →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q),admissible q Q r s →
    ∀v∈childBox q y M (childV N) Q r s,
      |(FieldIncidences.evaluation f v:ℝ)/(q:ℝ)|≤radius N q Q r v/2 →
      (∀c,0≤pointProxy N n q Q r C f v c ∧ pointProxy N n q Q r C f v c≤proxyCap N C*density N q Q r v) ∧
      (∀c,¬pointBad N n q Q r f v c → |pointProxy N n q Q r C f v c-density N q Q r v|≤density N q Q r v/64) ∧
      FifthChildRootLaw.conditionalMean N n Q r q f s (fun c => if pointBad N n q Q r f v c then 1 else 0)≤
        exp (-(70*ShortDescent.rate N)) := by
  filter_upwards [FifthChildProxy.scalarIdeal C Cp,FifthChildProxy.point rh C Cp,FifthChildProxy.radialCut C Cp,
    FifthChildProxy.finiteScalarPrice C Cp,FifthChildRootLaw.conditional,FifthOwnSeparated.coefficientPrices,
    retainedEndpoint 0 le_rfl] with N ideal control cut cost law sizes endpoint
  intro n q Q r y prime degree q2 qv qY M hQ hr f s hs v hv center
  let V := childV N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  let X := radius N q Q r v
  let d := density N q Q r v
  have data : PointData q y M V Q r s v := by
    with_reducible exact @pointData q y M V Q r s hQ hr v hv
  have qp := (Fact.out : q.Prime).pos
  have bp : 0<v.2 := (Nat.zero_le v.1).trans_lt data.below
  have bpR : 0<(v.2:ℝ) := Nat.cast_pos.mpr bp
  have bV := denominatorLe data.denominator
  have b2 : V≤2*v.2 := by
    have b := (denominatorData data.denominator).2.1
    exact (mul_comm v.2 2) ▸ (Nat.lt_mul_of_div_lt b (by decide)).le
  have strip : (childV N:ℝ)/2≤v.2 := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    have b : (V:ℝ)≤2*v.2 := by exact_mod_cast b2
    change (V:ℝ)≤_; linarith only [b])
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive data).ne'
  have hV : h≤M*V := stepBound data
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) bpR.le
  have t1 : t≤1 := (div_le_one bpR).mpr (Nat.cast_le.mpr data.below.le)
  let rt := childRoot f q2 qv hs data
  have minDegree : n+2≤N.size := by omega
  have hEq : rt.h.natAbs=h := Int.natAbs_neg _ |>.symm
  have rq : rt.q=(q:ℤ) := rfl
  have ctr : |(rt.F:ℝ)/(rt.q:ℝ)|≤ShortScorePhysicalWidth.outer N q rt.h.natAbs v.2 t/2 := by
    rw [hEq,rq,Int.cast_natCast]
    exact center
  have X0 : 0≤X := by
    dsimp only [X,radius,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have charges := control q h v.2 t qp qY hp strip bV t0 t1 hV
  have bad := ideal q n v.1 v.2 rt qp qY rq degree minDegree data.primitive data.below.le bp strip bV (hEq.symm ▸ hV) ctr
  rw [hEq] at bad
  let badTest := fun c : Fin (n+2)→ℤ => if pointBad N n q Q r f v c then (1:ℝ) else 0
  have testRange (c) : 0≤badTest c ∧ badTest c≤1 := by dsimp only [badTest]; split <;> norm_num
  have transfer := (law n Q r q degree q2 qY f s hs).2 badTest testRange
  change |FifthChildRootLaw.conditionalMean N n Q r q f s badTest-
    FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N)) id
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun c => exceptional N h X (dividedValue q Q r f v c))|≤_ at transfer
  rw [scalarChange f q2 qv s hs data] at transfer
  have price := (le_abs_self _).trans bad
  change FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N))
    (ScalarCoefficientPlane.target n v.1 v.2) rt.allowed (fun j => exceptional N h X (rt.divide j))≤_ at price
  change |FifthChildRootLaw.conditionalMean N n Q r q f s badTest-
    FibreWeights.conditioned (CoefficientLaw.raw (ShortScorePhysicalWidth.sigma N))
      (ScalarCoefficientPlane.target n v.1 v.2) rt.allowed (fun j => exceptional N h X (rt.divide j))|≤_ at transfer
  have qprice : FifthChildRootLaw.conditionalMean N n Q r q f s badTest≤exp (-(70*ShortDescent.rate N)) := by
    change _≤exp (-(70*ShortScoreDenominator.R N))
    linarith only [(abs_le.mp transfer).2,price,cost]
  refine ⟨?_,?_,qprice⟩
  · intro c
    have price := charges (dividedValue q Q r f v c).natAbs
    exact ⟨price.1,price.2.1⟩
  · intro c good
    let z := dividedValue q Q r f v c
    change ¬PhysicalScalarException.event h (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048)
      (FifthChildProxy.threshold N X) X z at good
    unfold PhysicalScalarException.event at good
    push_neg at good
    have absZ : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    obtain ⟨score,below,above⟩ := good
    have p := (charges z.natAbs).2.2 score
      ((cut X X0).trans_lt (absZ ▸ below)) (absZ ▸ below) (absZ ▸ above)
    have positive : 0<d := by
      have lower : X/(2*(cutoff N:ℝ)^(0:ℝ))≤X := by rw [rpow_zero,mul_one];exact div_le_self X0 (by norm_num)
      have fit := endpoint q h v.2 t X qp hp qY strip bV t0 t1 hV lower le_rfl
      have small : 1≤(⌊X⌋₊:ℝ) := by exact_mod_cast ((by decide : 1≤13).trans fit.2.2.2.1)
      exact div_pos (SmoothRatios.positive small) (zero_lt_one.trans_le small)
    change |pointProxy N n q Q r C f v c/d-1|≤1/64 at p
    rw [show pointProxy N n q Q r C f v c/d-1=(pointProxy N n q Q r C f v c-d)/d by field_simp,
      abs_div,abs_of_pos positive] at p
    exact (div_le_iff₀ positive).mp p |>.trans_eq (by ring)

def count (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (P : Finset (ℕ×ℕ))
    (a : Fin (n+2)→ℤ) : ℝ := ∑v∈P,pointCount N n q Q r f v a

def proxySum (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (P : Finset (ℕ×ℕ))
    (a : Fin (n+2)→ℤ) : ℝ := ∑v∈P,pointProxy N n q Q r C f v a

def residualSum (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (P : Finset (ℕ×ℕ))
    (a : Fin (n+2)→ℤ) : ℝ := ∑v∈P,pointResidual N n q Q r C f v a

def reference (N q Q r : ℕ) (P : Finset (ℕ×ℕ)) : ℝ := ∑v∈P,density N q Q r v

def badWeight (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (P : Finset (ℕ×ℕ))
    (a : Fin (n+2)→ℤ) : ℝ := ∑v∈P,if pointBad N n q Q r f v a then density N q Q r v else 0

theorem sumDecompose (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (P : Finset (ℕ×ℕ))
    (a : Fin (n+2)→ℤ) : count N n q Q r f P a=proxySum N n q Q r C f P a+residualSum N n q Q r C f P a := by
  unfold count proxySum residualSum
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold pointCount pointProxy pointResidual FifthChildProxy.proxy FifthChildSignedPair.ordinary
  ring

private theorem densityNonneg (N q Q r : ℕ) (v : ℕ×ℕ) : 0≤density N q Q r v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem deviation (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (P : Finset (ℕ×ℕ))
    (cap : ∀v∈P,∀a,0≤pointProxy N n q Q r C f v a ∧ pointProxy N n q Q r C f v a≤proxyCap N C*density N q Q r v)
    (typical : ∀v∈P,∀a,¬pointBad N n q Q r f v a → |pointProxy N n q Q r C f v a-density N q Q r v|≤density N q Q r v/64)
    (a : Fin (n+2)→ℤ) : |proxySum N n q Q r C f P a-reference N q Q r P|≤
      reference N q Q r P/64+(proxyCap N C+1)*badWeight N n q Q r f P a := by
  unfold proxySum reference badWeight
  rw [←sum_sub_distrib,sum_div,mul_sum,←sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v hv
  by_cases bad : pointBad N n q Q r f v a
  · rw [if_pos bad,abs_le]
    have dn := densityNonneg N q Q r v
    obtain ⟨lower,upper⟩ := cap v hv a
    constructor <;> linarith only [dn,lower,upper]
  · rw [if_neg bad,mul_zero,add_zero]
    exact typical v hv a bad

theorem exceptionMean (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (P : Finset (ℕ×ℕ))
    (ε : ℝ) (hp : 0<FifthOwnFieldCount.finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
      (restrict (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun _ => 1)))
    (bound : ∀v∈P,FifthChildRootLaw.conditionalMean N n Q r q f s
      (fun a => if pointBad N n q Q r f v a then 1 else 0)≤ε) :
    FifthChildRootLaw.conditionalMean N n Q r q f s (badWeight N n q Q r f P)≤reference N q Q r P*ε := by
  rw [expectationEq]
  unfold reference badWeight
  rw [sumExp _ hp,sum_mul]
  apply sum_le_sum
  intro v hv
  rw [show (fun a => if pointBad N n q Q r f v a then density N q Q r v else 0)=
      (fun a => density N q Q r v*(if pointBad N n q Q r f v a then 1 else 0)) from by
    funext a; split <;> simp_all,scaleExp,←expectationEq]
  exact mul_le_mul_of_nonneg_left (bound v hv) (densityNonneg N q Q r v)

def closePairs (N : ℕ) (P : Finset (ℕ×ℕ)) :=
  (P.product P).filter (fun vw => vw.1≠vw.2 ∧
    |(vw.2.1:ℝ)/vw.2.2-(vw.1.1:ℝ)/vw.1.2|<1/(ShortDescent.angleBins N:ℝ))

theorem squareBound (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (P : Finset (ℕ×ℕ)) (K ε : ℝ) (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size)
    (hp : 0<FifthOwnFieldCount.finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
      (restrict (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun _ => 1)))
    (cap : ∀v∈P,∀a,0≤pointProxy N n q Q r C f v a ∧ pointProxy N n q Q r C f v a≤proxyCap N C*density N q Q r v)
    (close : ∀ vw∈closePairs N P,FifthChildRootLaw.conditionalMean N n Q r q f s
      (fun a => pointCount N n q Q r f vw.1 a*pointCount N n q Q r f vw.2 a)≤
      K*(density N q Q r vw.1*density N q Q r vw.2))
    (far : ∀v∈P,∀w∈P,v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |FifthChildRootLaw.conditionalMean N n Q r q f s
        (fun a => pointResidual N n q Q r C f v a*pointResidual N n q Q r C f w a)|≤
        ε*(density N q Q r v*density N q Q r w)) (ε0 : 0≤ε) :
    FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => (residualSum N n q Q r C f P a)^2)≤
      P.card+(K+(proxyCap N C)^2)*(∑vw∈closePairs N P,density N q Q r vw.1*density N q Q r vw.2)+
        ε*(reference N q Q r P)^2 := by
  let S := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let E := expectation (σ:=ShortScorePhysicalWidth.sigma N) (j:=N.size) S
  let R := pointResidual N n q Q r C f
  let F := pointCount N n q Q r f
  let U := pointProxy N n q Q r C f
  let d := density N q Q r
  let L := proxyCap N C
  let A := P.product P
  let B := closePairs N P
  let diag := A.filter (fun vw => vw.1=vw.2)
  have test (a : Fin (n+2)→ℤ) : (residualSum N n q Q r C f P a)^2=∑vw∈A,R vw.1 a*R vw.2 a := by
    calc
      _ = ∑v∈P,∑w∈P,R v a*R w a := by
        change (∑v∈P,R v a)^2=∑v∈P,∑w∈P,R v a*R w a
        rw [pow_two,Finset.sum_mul]
        exact sum_congr rfl (fun x _ => Finset.mul_sum P (fun w => R w a) (R x a))
      _ = _ := (Finset.sum_product' (s:=P) (t:=P) (f:=fun v w => R v a*R w a)).symm
  rw [expectationEq,show (fun a => (residualSum N n q Q r C f P a)^2)=(fun a => ∑vw∈A,R vw.1 a*R vw.2 a) from funext test,sumExp _ hp]
  have each (vw : (ℕ×ℕ)×(ℕ×ℕ)) (mem : vw∈A) :
      E (fun a => R vw.1 a*R vw.2 a)≤
        (if vw.1=vw.2 then 1 else 0)+(if vw∈B then (K+L^2)*(d vw.1*d vw.2) else 0)+ε*(d vw.1*d vw.2) := by
    have inP := mem_product.mp mem
    have extra : 0≤ε*(d vw.1*d vw.2) := mul_nonneg ε0 (mul_nonneg (densityNonneg ..) (densityNonneg ..))
    by_cases same : vw.1=vw.2
    · have out : vw∉B := fun h => (mem_filter.mp h).2.1 same
      simp only [if_pos same,if_neg out,add_zero]
      have diagBound : E (fun a => R vw.1 a*R vw.2 a)≤1 := by
        rw [←constExp S hp 1]
        apply monoExp S sp jp hp
        intro a _
        rw [←same,←pow_two]
        exact (sq_le_one_iff_abs_le_one _).mpr (FifthChildSignedPair.rangeUnit _ _ _ _ _)
      linarith only [diagBound,extra]
    · by_cases near : vw∈B
      · simp only [if_neg same,if_pos near,zero_add]
        have bound : E (fun a => R vw.1 a*R vw.2 a)≤E (fun a => F vw.1 a*F vw.2 a)+L^2*(d vw.1*d vw.2) := by
          rw [←constExp S hp (L^2*(d vw.1*d vw.2)),←addExp]
          apply monoExp S sp jp hp
          intro a _
          have F0 (v) : 0≤F v a := ((PhysicalSignedPhase.Test.ordinary (y:=cutoff N)).unit
            (dividedValue q Q r f v a).natAbs).1
          obtain ⟨ul,vl⟩ := cap _ inP.1 a
          obtain ⟨ur,vr⟩ := cap _ inP.2 a
          have price := mul_le_mul vl vr ur (ul.trans vl)
          have cross₁ := mul_nonneg (F0 vw.1) ur
          have cross₂ := mul_nonneg (F0 vw.2) ul
          have obs (v) : R v a=F v a-U v a := by
            simp only [R,F,U,pointResidual,pointCount,pointProxy,FifthChildProxy.proxy,FifthChildSignedPair.ordinary]
            ring
          rw [obs,obs]
          nlinarith only [price,cross₁,cross₂]
        have paid := close vw near
        rw [expectationEq] at paid
        nlinarith only [paid,bound,extra]
      · simp only [if_neg same,if_neg near,zero_add]
        have gap : 1/(ShortDescent.angleBins N:ℝ)≤|(vw.2.1:ℝ)/vw.2.2-(vw.1.1:ℝ)/vw.1.2| := by
          by_contra! small
          exact near (mem_filter.mpr ⟨mem,same,small⟩)
        have bound := far _ inP.1 _ inP.2 same gap
        rw [expectationEq] at bound
        exact (le_abs_self _).trans bound
  apply (sum_le_sum each).trans
  have diagEq : diag=P.image (fun v => (v,v)) := by
    ext vw
    constructor
    · intro m
      obtain ⟨h,eq⟩ := mem_filter.mp m
      exact mem_image.mpr ⟨vw.1,(mem_product.mp h).1,Prod.ext rfl eq⟩
    · rintro m
      obtain ⟨v,h,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h,h⟩,rfl⟩
  have diagCard : diag.card=P.card := by
    have injective : Function.Injective (fun v : ℕ×ℕ => (v,v)) := fun _ _ eq => congrArg Prod.fst eq
    rw [diagEq,card_image_of_injective _ injective]
  have closeSub : B⊆A := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←mul_sum]
  have filterB : A.filter (fun vw => vw∈B)=B := filter_mem_eq_inter.trans (inter_eq_right.mpr closeSub)
  rw [filterB,←mul_sum,sum_const,nsmul_eq_mul,mul_one,diagCard]
  have refSq : (∑vw∈A,d vw.1*d vw.2)=(reference N q Q r P)^2 := by
    calc
      _ = ∑v∈P,∑w∈P,d v*d w := Finset.sum_product' (s:=P) (t:=P) (f:=fun v w => d v*d w)
      _ = _ := by
        change (∑v∈P,∑w∈P,d v*d w)=(∑v∈P,d v)^2
        rw [pow_two,Finset.sum_mul]
        exact sum_congr rfl (fun x _ => (Finset.mul_sum P d (d x)).symm)
  rw [refSq]

/-- Concentration around the same finite rooted coefficient mean. All
probabilities use the actual admissible root mask and original tape. -/
theorem halfMean (N n q Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (P : Finset (ℕ×ℕ))
    (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (D0 : 0≤D N)
    (hp : 0<FifthOwnFieldCount.finiteMean (ShortScorePhysicalWidth.sigma N) N.size (n+2)
      (restrict (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun _ => 1)))
    (cap : ∀v∈P,∀a,0≤pointProxy N n q Q r C f v a ∧ pointProxy N n q Q r C f v a≤proxyCap N C*density N q Q r v)
    (typical : ∀v∈P,∀a,¬pointBad N n q Q r f v a → |pointProxy N n q Q r C f v a-density N q Q r v|≤density N q Q r v/64)
    (dp : 0<reference N q Q r P) :
    let D₀ := reference N q Q r P
    let μ := FifthChildRootLaw.conditionalMean N n Q r q f s (count N n q Q r f P)
    let M := FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => (residualSum N n q Q r C f P a)^2)
    let B := (proxyCap N C+1)*FifthChildRootLaw.conditionalMean N n Q r q f s (badWeight N n q Q r f P)
    M≤D₀^2/512 → B≤D₀/64 →
    (7/8)*D₀≤μ ∧ μ≤(9/8)*D₀ ∧
    FifthChildRootLaw.conditionalMean N n Q r q f s (fun a => if count N n q Q r f P a<μ/2 then 1 else 0)≤
      16*M/D₀^2+8*B/D₀ := by
  intro D₀ μ M B mBound bBound
  let S := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let E := expectation (σ:=ShortScorePhysicalWidth.sigma N) (j:=N.size) S
  let Z := count N n q Q r f P
  let R := residualSum N n q Q r C f P
  let A := fun a => (proxyCap N C+1)*badWeight N n q Q r f P a
  have aa : E A=B := by dsimp only [E,A,B];rw [scaleExp,←expectationEq]
  have zz : E Z=μ := (expectationEq f s _).symm
  have rr : E (fun a => (R a)^2)=M := (expectationEq f s _).symm
  have Dp : 0<D₀ := dp
  have B0 (a) : 0≤A a := by
    apply mul_nonneg
    · unfold proxyCap
      exact add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg D0 _)) zero_le_one
    · apply sum_nonneg
      intro v _hv
      split
      · exact densityNonneg ..
      · exact le_rfl
  have point (a) : |Z a-D₀|≤(5/64)*D₀+A a+(4/D₀)*(R a)^2 := by
    have diff := deviation N n q Q r C f P cap typical a
    have sum := sumDecompose N n q Q r C f P a
    change Z a=proxySum N n q Q r C f P a+R a at sum
    rw [sum,show proxySum N n q Q r C f P a+R a-D₀=proxySum N n q Q r C f P a-D₀+R a by ring]
    have wide : |R a|≤D₀/16+(4/D₀)*(R a)^2 := by
      apply (le_of_mul_le_mul_right _ Dp)
      have eq : (D₀/16+(4/D₀)*(R a)^2)*D₀=D₀^2/16+4*(R a)^2 := by field_simp <;> ring
      rw [eq]
      nlinarith only [sq_nonneg (|R a|-D₀/8),sq_abs (R a)]
    exact (abs_add_le _ _).trans (by dsimp only [D₀,A] at *;linarith only [diff,wide])
  have upper := monoExp S sp jp hp Z (fun a => (69/64)*D₀+A a+(4/D₀)*(R a)^2) (fun a _ => by
    change Z a≤(69/64)*D₀+A a+(4/D₀)*(R a)^2
    linarith only [(abs_le.mp (point a)).2])
  have lower := monoExp S sp jp hp (fun a => (59/64)*D₀+(-1)*A a+(-4/D₀)*(R a)^2) Z (fun a _ => by
    change (59/64)*D₀+(-1)*A a+(-4/D₀)*(R a)^2≤Z a
    have pp := (abs_le.mp (point a)).1
    simp only [neg_div,neg_mul,one_mul]
    linarith only [pp])
  rw [addExp,addExp,constExp S hp,scaleExp S (4/D₀) (fun a => (R a)^2)] at upper
  change E Z≤(69/64)*D₀+E A+(4/D₀)*E (fun a => (R a)^2) at upper
  rw [aa,rr,zz] at upper
  rw [addExp,addExp,constExp S hp,scaleExp S (-1) A,scaleExp S (-4/D₀) (fun a => (R a)^2)] at lower
  change (59/64)*D₀+(-1)*E A+(-4/D₀)*E (fun a => (R a)^2)≤E Z at lower
  rw [aa,rr,zz] at lower
  have mPrice : (4/D₀)*M≤D₀/128 := (mul_le_mul_of_nonneg_left mBound (div_nonneg (by norm_num) Dp.le)).trans_eq (by field_simp <;> ring)
  have muTop : μ≤(9/8)*D₀ := by linarith only [upper,bBound,mPrice,Dp.le]
  have muLow : (7/8)*D₀≤μ := by rw [neg_div,neg_mul] at lower;linarith only [lower,bBound,mPrice,Dp.le]
  refine ⟨muLow,muTop,?_⟩
  let Rb := fun a => if D₀^2/16≤(R a)^2 then (1:ℝ) else 0
  let Ab := fun a => if D₀/8≤A a then (1:ℝ) else 0
  have containment (a) : (if Z a<μ/2 then (1:ℝ) else 0)≤Rb a+Ab a := by
    by_cases rb : D₀^2/16≤(R a)^2
    · rw [show Rb a=1 from if_pos rb]
      have z : 0≤Ab a := by dsimp only [Ab]; split <;> norm_num
      split <;> linarith only [z]
    by_cases ab : D₀/8≤A a
    · rw [show Rb a=0 from if_neg rb,show Ab a=1 from if_pos ab,zero_add]
      split <;> norm_num
    rw [show Rb a=0 from if_neg rb,show Ab a=0 from if_neg ab,add_zero]
    apply le_of_eq
    apply if_neg
    have rr : -D₀/4≤R a := by
      by_contra! low
      have mag : D₀/4≤ -(R a) := by linarith only [low]
      have sq := pow_le_pow_left₀ (div_nonneg Dp.le (by norm_num : (0:ℝ)≤4)) mag 2
      rw [neg_sq] at sq
      exact rb (by nlinarith only [sq])
    have dd := (abs_le.mp (deviation N n q Q r C f P cap typical a)).1
    change -(D₀/64+A a)≤proxySum N n q Q r C f P a-D₀ at dd
    have same := sumDecompose N n q Q r C f P a
    change Z a=proxySum N n q Q r C f P a+R a at same
    linarith only [same,rr,dd,not_le.mp ab,muTop,Dp]
  rw [expectationEq]
  have deb := monoExp S sp jp hp _ _ (fun a _ => containment a)
  rw [addExp] at deb
  have pR := markov S sp jp hp (fun a => (R a)^2) (D₀^2/16) (div_pos (sq_pos_of_pos Dp) (by norm_num))
    (fun a _ => sq_nonneg (R a))
  have pA := markov S sp jp hp A (D₀/8) (div_pos Dp (by norm_num)) (fun a _ => B0 a)
  change E Rb≤E (fun a => (R a)^2)/(D₀^2/16) at pR
  change E Ab≤E A/(D₀/8) at pA
  rw [rr] at pR
  rw [aa] at pA
  exact deb.trans ((add_le_add pR pA).trans_eq (by field_simp <;> ring))

theorem thinPrices (C A : ℝ) (A0 : 0≤A) (k : ℕ) : ∀ᶠ N : ℕ in atTop,
    0<(ShortDescent.angleBins N:ℝ) ∧
    (FifthOwnFieldCount.jointCap N k+(proxyCap N C)^2)*(4*A)/(ShortDescent.angleBins N:ℝ)≤exp (-(65*ShortDescent.rate N)) := by
  let α := 64*(C+2)+1
  let β := max ((2*k:ℕ):ℝ) (2*α)
  let F := 1+4*A*((3:ℝ)^k+5)
  have F1 : 1≤F := by
    dsimp only [F]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) A0) (by positivity))
  have fp := zero_lt_one.trans_le F1
  have powerLog := IntegerInputScales.Dtop.eventually (TiltedLimits.logBudget (β+log F) (by norm_num : (0:ℝ)<13/100))
  have angles := IntegerInputScales.Dtop.eventually (TiltedLimits.powers 66 (13/100) (1/6) (by norm_num))
  filter_upwards [powerLog,angles,IntegerInputScales.geometry,IntegerInputScales.Dtop.eventually_ge_atTop (exp 1),
    eventually_gt_atTop (0:ℕ)] with N price size geo logSize np
  let D := IntegerInputScales.D N
  let R := ShortDescent.rate N
  let J := (ShortDescent.angleBins N:ℝ)
  have d0 := zero_lt_one.trans_le geo.1
  have lam1 := geo.2.1
  have ln : log (N:ℝ)=D*IntegerInputScales.lam N :=
    (div_mul_cancel₀ _ (zero_lt_one.trans_le lam1).ne').symm
  have jUpper : (N.size:ℝ)≤3*D^2 := by
    have cap := IntegerInputScales.logSize np
    have lamD : IntegerInputScales.lam N≤D := geo.2.2.2.2
    have D2 : (1:ℝ)≤D^2 := one_le_pow₀ (n := _) geo.1
    nlinarith only [cap,ln,mul_le_mul_of_nonneg_left lamD d0.le,D2]
  have b₁ : ((2*k:ℕ):ℝ)≤β := le_max_left _ _
  have b₂ : 2*α≤β := le_max_right _ _
  have b0 : 0≤β := (Nat.cast_nonneg _).trans b₁
  have kp : (N.size:ℝ)^k≤((3:ℝ)^k)*D^β := calc
    _ ≤ (3*D^2)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) jUpper _
    _ = ((3:ℝ)^k)*D^((2*k:ℕ):ℝ) := by rw [mul_pow,←pow_mul,rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le geo.1 b₁) (by positivity)
  have lp : (proxyCap N C)^2≤4*D^β := calc
    _ = 4*D^(2*α) := by
      change (2*D^α)^2=_
      have h : D^α*D^α=D^(2*α) := by rw [←rpow_add d0]; congr 1; ring
      rw [←h]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le geo.1 b₂) (by norm_num)
  have joined : (FifthOwnFieldCount.jointCap N k+(proxyCap N C)^2)*(4*A)≤F*D^β := by
    have bound : FifthOwnFieldCount.jointCap N k+(proxyCap N C)^2≤((3:ℝ)^k+5)*D^β := by
      unfold FifthOwnFieldCount.jointCap
      linarith only [kp,lp,one_le_rpow geo.1 b0]
    exact (mul_le_mul_of_nonneg_right bound (by positivity)).trans
      (by dsimp only [F]; nlinarith only [rpow_nonneg d0.le β])
  have logD : 1≤log D := (log_exp (1:ℝ)).symm.trans_le (log_le_log (exp_pos _) logSize)
  have logF := log_nonneg F1
  have pay : F*D^β≤exp R := by
    rw [rpow_def_of_pos d0,←exp_log fp,←exp_add]
    apply exp_le_exp.mpr
    change (β+log F)*log D≤R at price
    linarith only [price,mul_le_mul_of_nonneg_left logD logF]
  have jbig : exp (66*R)≤J := by
    dsimp only [J,ShortDescent.angleBins]
    apply le_trans _ (Nat.le_ceil (ShortDescent.angleScale N))
    unfold ShortDescent.angleScale
    apply exp_le_exp.mpr
    have lamSq : 1≤(IntegerInputScales.lam N)^2 := one_le_pow₀ (n := _) lam1
    exact size.trans (le_mul_of_one_le_right (rpow_nonneg d0.le _) lamSq)
  have jp := (exp_pos _).trans_le jbig
  refine ⟨jp,?_⟩
  calc
    _ ≤ exp R/exp (66*R) := (div_le_div_of_nonneg_right (joined.trans pay) jp.le).trans
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) jbig)
    _ = _ := by rw [←exp_sub]; congr 1;ring

theorem weightedClose (N q Q r : ℕ) (S : Finset (ℕ×ℕ)) {d A : ℝ} (d0 : 0≤d) (A0 : 0≤A)
    (Jp : 0<(ShortDescent.angleBins N:ℝ))
    (compare : ∀v∈S,d≤density N q Q r v ∧ density N q Q r v≤2*d)
    (close : ((closePairs N S).card:ℝ)≤A*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ)) :
    (∑vw∈closePairs N S,density N q Q r vw.1*density N q Q r vw.2)≤
      (4*A)/(ShortDescent.angleBins N:ℝ)*(reference N q Q r S)^2 := by
  have lower : (S.card:ℝ)*d≤reference N q Q r S := by
    unfold reference
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun v hv => (compare v hv).1)
  have pow := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d0) lower 2
  calc
    _ ≤ ∑ _vw∈closePairs N S,(2*d)*(2*d) := by
      apply sum_le_sum
      intro vw h
      have m := mem_product.mp (mem_filter.mp h).1
      exact mul_le_mul (compare _ m.1).2 (compare _ m.2).2 ((d0.trans (compare _ m.2).1)) (by positivity)
    _ = ((closePairs N S).card:ℝ)*(2*d)*(2*d) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ (A*(S.card:ℝ)^2/(ShortDescent.angleBins N:ℝ))*(2*d)*(2*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right close (by positivity)) (by positivity)
    _ = (4*A)/(ShortDescent.angleBins N:ℝ)*((S.card:ℝ)*d)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pow (by positivity)

theorem pointDensity (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (q y Q r : ℕ) (s : ZMod q),0<q → q≤childY N →
    let M := ShortScorePhysicalWidth.fieldM N
    Q∈fieldPrimes M → r∈offsets M → 2≤childV N →
    let d := exp (-(1/4:ℝ))*FifthChildProxy.boxDensity N q
    ∀v∈childBox q y M (childV N) Q r s,
      0<d ∧ exp (-(2048*H N))≤density N q Q r v ∧ d≤density N q Q r v ∧ density N q Q r v≤2*d := by
  filter_upwards [FifthChildProxy.boxDensityNear rh (1/4) (by norm_num),retainedEndpoint 0 le_rfl,
    densityFloor rh,FifthChildRationalPopulation.childExponent] with N near endp floor ex
  intro q y Q r s qp qY M hQ hr V2 d v hv
  let V := childV N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  let X := radius N q Q r v
  have data : PointData q y M V Q r s v := by
    with_reducible exact @pointData q y M V Q r s hQ hr v hv
  have Mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have bp : 0<v.2 := (Nat.zero_le v.1).trans_lt data.below
  have br : 0<(v.2:ℝ) := Nat.cast_pos.mpr bp
  have bV := denominatorLe data.denominator
  have bL : V≤2*v.2 := by
    exact (mul_comm v.2 2) ▸ (Nat.lt_mul_of_div_lt (denominatorData data.denominator).2.1 (by decide)).le
  have strip : (childV N:ℝ)/2≤v.2 := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
    have b : (V:ℝ)≤2*v.2 := by exact_mod_cast bL
    change (V:ℝ)≤_; linarith only [b])
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive data).ne'
  have hb : h≤M*V := stepBound data
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) br.le
  have t1 : t≤1 := (div_le_one br).mpr (Nat.cast_le.mpr data.below.le)
  have a0 : 0<(childV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have a1 : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have range : log (childY N:ℝ)/2≤log (childV N:ℝ) := ex.2.2.1
  have qcap : q≤V^2 := qY.trans ((Nat.cast_le (α:=ℝ)).mp (by
    rw [Nat.cast_pow];apply (log_le_log_iff a1 (pow_pos a0 _)).mp;rw [log_pow];push_cast;linarith only [range]))
  have det : q*1≤2*V^2 := by rw [Nat.mul_one];exact qcap.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hlow : (M:ℝ)*(V:ℝ)/8≤h := by
    have hh : M*V≤16*FifthSourceIdealPair.rationalHeight Q r v := data.heightLower
    have hh' : (M:ℝ)*V≤16*(FifthSourceIdealPair.rationalHeight Q r v:ℝ) := by exact_mod_cast hh
    have eq : h=2*FifthSourceIdealPair.rationalHeight Q r v := by dsimp only [h];rw [stepHeight data];rfl
    rw [eq];push_cast;linarith only [hh']
  obtain ⟨p,lo,hi⟩ := near q h v.2 1 t Mp V2 qp qcap qY hp (by decide) strip bV det t0 t1 hlow hb
  have X0 : 0≤X := by
    dsimp only [X,radius,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have fit : X/(2*(cutoff N:ℝ)^(0:ℝ))≤X := by rw [rpow_zero,mul_one];exact div_le_self X0 (by norm_num)
  obtain ⟨_,_,_,big,xL,xU⟩ := endp q h v.2 t X qp hp qY strip bV t0 t1 hb fit le_rfl
  have f := floor ⌊X⌋₊ ((by decide : 0<13).trans_le big) xL xU
  have two : exp (1/4:ℝ)≤2*exp (-(1/4:ℝ)) := by
    have b : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,exp_le_exp]
    linarith only [b]
  exact ⟨mul_pos (exp_pos _) p,f,lo,hi.trans ((mul_le_mul_of_nonneg_right two p.le).trans_eq (by
    dsimp only [d];ring))⟩

theorem diagonalBudget : ∀ᶠ N : ℕ in atTop,
    2*exp (4096*H N)/exp (FifthOwnRationalPopulation.workScale N/1000000)≤exp (-(65*ShortDescent.rate N)) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,grow.eventually_ge_atTop 5000000000] with N geo big
  have dp := zero_lt_one.trans_le geo.1
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have hl : ShortDescent.rate N≤H N := (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1/3)).trans
    (le_mul_of_one_le_right (rpow_nonneg dp.le _) geo.2.1)
  have ab := mul_le_mul_of_nonneg_right (show (5000000000:ℝ)≤slopeScale N from big) (zero_le_one.trans H1)
  change 5000000000*H N≤FifthOwnRationalPopulation.workScale N at ab
  rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_sub,exp_le_exp]
  linarith only [ab,hl,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem proxyBudget (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    (proxyCap N C+1)*exp (-(70*ShortDescent.rate N))≤exp (-(69*ShortDescent.rate N)) := by
  let A := 64*(C+2)+1
  have A0 : 0≤A := by dsimp only [A];linarith only [Cp]
  filter_upwards [geometry,Dtop.eventually_ge_atTop (exp 1),
    Dtop.eventually (TiltedLimits.logBudget (A+log 3) (by norm_num : (0:ℝ)<13/100))] with N geo enough price
  have dp := zero_lt_one.trans_le geo.1
  have ld : 1≤log (D N) := by rw [←log_exp (1:ℝ)];exact log_le_log (exp_pos _) enough
  have bound : proxyCap N C+1≤exp (ShortDescent.rate N) := by
    have top : proxyCap N C+1≤3*(D N)^A := by
      unfold proxyCap
      change 2*(D N)^A+1≤_
      linarith only [one_le_rpow geo.1 A0]
    apply top.trans
    rw [rpow_def_of_pos dp,←exp_log (by norm_num : (0:ℝ)<3),←exp_add,exp_le_exp]
    change (A+log 3)*log (D N)≤ShortDescent.rate N at price
    nlinarith only [price,mul_le_mul_of_nonneg_left ld (log_nonneg (by norm_num : (1:ℝ)≤3))]
  exact (mul_le_mul_of_nonneg_right bound (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)

end FifthChildFieldCount
