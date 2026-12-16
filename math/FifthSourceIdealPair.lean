module

public import FifthIncoming
public import ScalarConditioned
public import PhysicalScalarException
public import PhysicalCentralRows
public import PhysicalCommonContent
public import VectorCoefficientLaw

@[expose] public section

/-! Astra 6.2. The ideal Gaussian on the actual fifth-box polynomial,
with the root condition at a primitive source point carried to its
scalar integer evaluation. -/
noncomputable section
namespace FifthSourceIdealPair
open Finset Real FifthIncoming
open scoped BigOperators Classical

def multiplier (Q r : ℕ) (v : ℕ×ℕ) : ℤ := 2*((Q:ℤ)*v.1-(r:ℤ)*v.2)

theorem denominatorUnit {q y M V P Q r : ℕ} [Fact q.Prime]
    (qv : q≤V/2) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    v.2.Coprime q := by
  have hb := (sourcePointGeometry s hq hr hv).2.2.2.2.1
  exact (primeCoprime Fact.out (denominatorData hb).1 (qv.trans_lt (denominatorData hb).2.1)).symm

theorem multiplierModUnit {q y M V P Q r : ℕ} [Fact q.Prime] (q2 : 2<q)
    (qv : q≤V/2) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    (multiplier Q r v:ZMod q)≠0 := by
  have bu := (ZMod.isUnit_iff_coprime v.2 q).mpr (denominatorUnit qv hq hr s hv)
  have rt := (sourcePointGeometry s hq hr hv).2.2.2.2.2
  have z2 : (2:ZMod q)≠0 := fun h => (not_le.mpr q2)
    (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have nz : ((Q:ZMod q)*s-r)≠0 := sub_ne_zero.mpr (Ne.symm hs)
  have mul : (multiplier Q r v:ZMod q)=2*(((Q:ZMod q)*s-r)*v.2) := by
    unfold multiplier
    push_cast
    rw [rt]
    ring
  rw [mul]
  exact mul_ne_zero z2 (mul_ne_zero nz bu.ne_zero)

theorem multiplierUnit {q y M V P Q r : ℕ} [Fact q.Prime] (q2 : 2<q)
    (qv : q≤V/2) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    IsCoprime (q:ℤ) (multiplier Q r v) := by
  have hu := multiplierModUnit q2 qv hq hr s hs hv
  rw [Int.isCoprime_iff_gcd_eq_one]
  change q.Coprime (multiplier Q r v).natAbs
  apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
  intro dv
  exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd_left.mpr dv))

def makeRoot (q : ℕ) [Fact q.Prime] (F h : ℤ) (hu : (h:ZMod q)≠0)
    (unit : IsCoprime (q:ℤ) h) : ScalarConditioned.Root := by
  let j : ℤ := ((-(F:ZMod q)/(h:ZMod q)).val:ℕ)
  let x : ℤ := (F+h*j)/(q:ℤ)
  have modj : (j:ZMod q)=-(F:ZMod q)/(h:ZMod q) := by
    dsimp [j]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have congruence : ((F+h*j:ℤ):ZMod q)=0 := by
    push_cast
    rw [modj]
    field_simp
    ring
  have dv : (q:ℤ)∣F+h*j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp congruence
  refine ⟨F,h,q,j,x,Int.natCast_pos.mpr (Fact.out : q.Prime).pos,?_,unit,?_⟩
  · intro zero
    simp [zero] at hu
  · exact (Int.mul_ediv_cancel' dv).symm

def sourceRoot {n q y M V P Q r : ℕ} [Fact q.Prime] (f : Fin ((n+2)+1)→ℤ)
    (q2 : 2<q) (qv : q≤V/2) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) (hs : admissible q Q r s) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) : ScalarConditioned.Root :=
  makeRoot q (FieldIncidences.evaluation f v) (multiplier Q r v)
    (multiplierModUnit q2 qv hq hr s hs hv) (multiplierUnit q2 qv hq hr s hs hv)

def cofactorTest (z : ℕ) (v : ℤ) : ℝ := if SmoothIntervals.smooth z v.natAbs then 1 else 0

theorem cofactorRange (z : ℕ) (v : ℤ) : 0≤cofactorTest z v ∧ cofactorTest z v≤1 := by
  unfold cofactorTest
  split <;> norm_num

theorem listCoordinate {d : ℕ} (c : Fin d→ℤ) (i : Fin d) :
    drawCoordinate (VectorCoefficientLaw.listed c) i.val=c i := by
  simp [drawCoordinate,VectorCoefficientLaw.listed,List.getElem?_ofFn,i.isLt]

theorem listedObservation {n Q r : ℕ} (f : Fin ((n+2)+1)→ℤ) (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) :
    FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed c)) v =
      FieldIncidences.evaluation f v+multiplier Q r v*ScalarCoefficientPlane.target n v.1 v.2 c := by
  obtain ⟨a,b⟩ := v
  rw [sampledFormValue f (VectorCoefficientLaw.listed c) (by simp [VectorCoefficientLaw.listed])]
  simp only [multiplier,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous,Prod.fst,Prod.snd]
  simp_rw [listCoordinate]
  rfl

theorem pointSlope {q y M V P Q r : ℕ} [Fact q.Prime] (qv : q≤V/2)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) :
    FieldIncidences.slope q v=s.val := by
  have bv := (ZMod.isUnit_iff_coprime v.2 q).mpr (denominatorUnit qv hq hr s hv)
  have eq := (sourcePointGeometry s hq hr hv).2.2.2.2.2
  unfold FieldIncidences.slope
  rw [eq,mul_assoc,mul_inv_cancel₀ bv.ne_zero,mul_one]

theorem pointTestAtEvaluation {n q y z M V P Q r : ℕ} [Fact q.Prime] (f : Fin ((n+2)+1)→ℤ)
    (q2 : 2<q) (qv : q≤V/2) (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s)
    (c : Fin (n+2)→ℤ) :
    let R := sourceRoot f q2 qv hq hr s hs hv
    let j := ScalarCoefficientPlane.target n v.1 v.2 c
    sourcePointTest q z Q r f s v (VectorCoefficientLaw.listed c)=
      R.allowed.indicator (fun j => cofactorTest z (R.divide j)) j := by
  intro R j
  let F := sampledForm Q r f (VectorCoefficientLaw.listed c)
  have observation : FieldIncidences.evaluation F v=R.F+R.h*j := listedObservation f v c
  have denom := denominatorUnit qv hq hr s hv
  have slope := pointSlope qv hq hr s hv
  have equivalent : FieldIncidences.isRoot F q s.val ↔ q∣FieldIncidences.norm F v := by
    rw [←slope]
    exact (FieldIncidences.rootAtSlope F v denom).symm
  have rootDvd : j∈R.allowed ↔ q∣FieldIncidences.norm F v := by
    change (q:ℤ)∣R.F+R.h*j ↔ q∣(FieldIncidences.evaluation F v).natAbs
    rw [←observation,Int.ofNat_dvd_left]
  have present : none∉VectorCoefficientLaw.listed c := by
    intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    cases hi
  change (if none∉VectorCoefficientLaw.listed c ∧ FieldIncidences.isRoot F q s.val ∧
      q∣FieldIncidences.norm F v ∧ SmoothIntervals.smooth z (FieldIncidences.norm F v/q) then 1 else 0)=_
  by_cases h : j∈R.allowed
  · have dj := rootDvd.mp h
    have num : FieldIncidences.norm F v/q=(R.divide j).natAbs := by
      change (FieldIncidences.evaluation F v).natAbs/q=_
      rw [observation,ScalarConditioned.Root.divide]
      change (R.F+R.h*j).natAbs/q=((R.F+R.h*j)/(q:ℤ)).natAbs
      have dvd : (q:ℤ) ∣ R.F+R.h*j := Int.ofNat_dvd_left.mpr (observation ▸ dj)
      simp [Int.natAbs_ediv,dvd]
    simp only [present,true_and,equivalent,dj,num,Set.indicator_of_mem h,cofactorTest,
      not_false_eq_true]
  · have dj := mt rootDvd.mpr h
    simp only [dj,false_and,and_false,if_false,Set.indicator_of_notMem h]

/-- The ideal sampler's actual marked point test is pushed to its
one-dimensional coefficient fibre with the exact denominator of the
unconditioned law. -/
theorem idealPushforward {n q y z M V P Q r : ℕ} [Fact q.Prime] {σ : ℝ} (sp : 1≤σ)
    (f : Fin ((n+2)+1)→ℤ) (q2 : 2<q) (qv : q≤V/2)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    let R := sourceRoot f q2 qv hq hr s hs hv
    let t := ScalarCoefficientPlane.target n v.1 v.2
    SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2) (sourcePointTest q z Q r f s v)=
      FibreWeights.mean (CoefficientLaw.mass (CoefficientLaw.raw σ) t)
        (R.allowed.indicator (fun j => cofactorTest z (R.divide j))) := by
  intro R t
  let tester := R.allowed.indicator (fun j => cofactorTest z (R.divide j))
  have range (j : ℤ) : |tester j|≤1 := by
    by_cases h : j∈R.allowed
    · rw [show tester j=cofactorTest z (R.divide j) from Set.indicator_of_mem h _]
      rw [abs_of_nonneg (cofactorRange _ _).1]
      exact (cofactorRange _ _).2
    · simp [tester,Set.indicator_of_notMem h]
  have massSum := CoefficientLaw.summable (k:=n+2) sp
  have nz (xs : Fin (n+2)→ℤ) : 0≤CoefficientLaw.raw σ xs := (exp_pos _).le
  rw [VectorCoefficientLaw.physical sp _ _ (fun xs => sourcePointUnit f s v xs)]
  unfold FibreWeights.mean
  have num := (CoefficientLaw.regroup t _ massSum nz tester range).tsum_eq
  have den := (CoefficientLaw.regroup t _ massSum nz (fun _ => 1) (fun _ => by norm_num)).tsum_eq
  simp only [mul_one] at den
  rw [den,num]
  congr 1
  exact tsum_congr (fun c => by
    change CoefficientLaw.raw σ c*sourcePointTest q z Q r f s v (VectorCoefficientLaw.listed c)=
      CoefficientLaw.raw σ c*tester (t c)
    rw [pointTestAtEvaluation f q2 qv hq hr s hs hv c])

open ScalarConditioned GaussianFibres GaussianSlice FibreWeights

def scalarWidth (n : ℕ) (v : ℕ×ℕ) (σ : ℝ) : ℝ :=
  σ*((v.2:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)‖)

def scalarError (v : ℕ×ℕ) (σ : ℝ) : ℝ :=
  thetaError (σ/sqrt ((v.1:ℝ)^2+(v.2:ℝ)^2))

def dividedWidth (R : Root) (S : ℝ) : ℝ :=
  S*(R.h.natAbs:ℝ)/(R.q:ℝ)

def center (R : Root) : ℝ := (R.F:ℝ)/R.q

def coreCount (R : Root) (z : ℕ) (S A : ℝ) : ℝ :=
  ∑i∈GaussianSlice.window (dividedWidth R S) R.h.natAbs R.x₀ (center R) A,
    cofactorTest z (PhysicalCentralRows.physical R.x₀ R.h.natAbs i)

theorem unrestrictedModel {n : ℕ} (v : ℕ×ℕ) (vb : 0<v.2) (prim : v.1.Coprime v.2)
    {σ : ℝ} (sp : 1≤σ) (fine : scalarError v σ<1) (f : ℤ→ℝ)
    (bounds : ∀j,0≤f j ∧ f j≤1) :
    mean (CoefficientLaw.mass (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)) f≤
      ((1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1))*
        mean (fun j : ℤ => gaussian (scalarWidth n v σ) j) f := by
  obtain ⟨u,w,bez⟩ := prim.isCoprime
  have bp : 0<(v.2:ℤ) := Int.natCast_pos.mpr vb
  let e := scalarError v σ
  let t := ScalarCoefficientPlane.target n v.1 v.2
  let a := CoefficientLaw.mass (CoefficientLaw.raw σ) t
  let B := ScalarCoefficientPlane.lineWeight n v.1 v.2 σ
  let C := KernelSmoothing.scaleProduct σ (LinearCoefficientFibre.columns (n+1) (LinearCoefficientFibre.realLine v.1 v.2))
  let S := scalarWidth n v σ
  have mass := CoefficientLaw.massSummable t _ (CoefficientLaw.summable sp)
    (fun _ => (exp_pos _).le)
  have raw := ScalarCoefficientPlane.actualBounds n v.1 v.2 u w bp bez (zero_lt_one.trans_le sp) fine
  change ∀j:ℤ,(1-e)^(n+1)*B j≤a j ∧ a j≤(1+e)^(n+1)*B j at raw
  have ep : 0≤e := thetaErrorNonneg (div_pos (zero_lt_one.trans_le sp)
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (Nat.cast_pos.mpr vb)))))
  have lp : 0<(1-e)^(n+1) := pow_pos (sub_pos.mpr fine) _
  have up : 0<(1+e)^(n+1) := pow_pos (by linarith only [ep]) _
  have bp' (j : ℤ) : 0<B j := by
    obtain ⟨c,hc⟩ := ScalarCoefficientPlane.targetOnto n v.1 v.2 u w bp.ne' bez j
    let T := {c₀ : Fin (n+2)→ℤ // t c₀=j}
    let ct : T := ⟨c,hc⟩
    have sm := (CoefficientLaw.summable sp).subtype (fun c₀ : Fin (n+2)→ℤ => t c₀=j)
    have p : 0<a j := FibreWeights.positive sm (fun _ => (exp_pos _).le) (j:=ct) (exp_pos _)
    exact pos_of_mul_pos_right (p.trans_le (raw j).2) up.le
  have smB : Summable B := Summable.of_nonneg_of_le (fun j => (bp' j).le)
    (fun j => (le_div_iff₀ lp).mpr ((mul_comm _ _).le.trans (raw j).1)) (mass.div_const _)
  have Cp : 0<C := pos_of_mul_pos_left (bp' 0) (exp_pos _).le
  have mag (j) : |f j|≤1 := by rw [abs_of_nonneg (bounds j).1]; exact (bounds j).2
  have lr : (1-e)^(n+1)≤(1+e)^(n+1) :=
    pow_le_pow_left₀ (sub_pos.mpr fine).le (by linarith only [ep]) _
  have ratio := FibreWeights.tilted lp lr
    mass smB (fun j => (bp' j).le)
    (FibreWeights.positive smB (fun j => (bp' j).le) (bp' 0))
    (fun j => (raw j).1) (fun j => (raw j).2) f mag
  have zmean (m : ℤ→ℝ) (hz : ∀j,0≤m j) : 0≤mean m f :=
    div_nonneg (tsum_nonneg (fun j => mul_nonneg (hz j) (bounds j).1)) (tsum_nonneg hz)
  have Bto : mean B f=mean (fun j : ℤ => gaussian S j) f :=
    FibreReindex.scaleMean Cp.ne' _ _
  have same (j : ℤ) : |f j|=f j := abs_of_nonneg (bounds j).1
  simp_rw [same] at ratio
  rw [abs_of_nonneg (zmean _ (fun j => (bp' j).le)),Bto] at ratio
  change mean a f≤((1+e)^(n+1)/(1-e)^(n+1))*mean (fun j : ℤ => gaussian S j) f
  exact (le_abs_self _).trans (ratio.trans_eq (by ring))

theorem numeratorReindex (R : Root) {S : ℝ} (Sp : 0<S) (z : ℕ) :
    (∑' j : ℤ,gaussian S j*R.allowed.indicator (fun j => cofactorTest z (R.divide j)) j)=
      ∑'i : ℤ,GaussianSlice.weight (dividedWidth R S) R.h.natAbs R.x₀ (center R) i*
        cofactorTest z (PhysicalCentralRows.physical R.x₀ R.h.natAbs i) := by
  let f := fun j => cofactorTest z (R.divide j)
  have rest (j : ℤ) : gaussian S j*R.allowed.indicator f j=
      R.allowed.indicator (fun j => gaussian S j*f j) j := by
    by_cases h : j∈R.allowed <;> simp [Set.indicator,h]
  change (∑' j : ℤ, gaussian S j * R.allowed.indicator f j) = _
  simp only [rest]
  rw [R.support,←_root_.tsum_subtype,tsum_range (fun j : ℤ => gaussian S j*f j) R.labelInj]
  let E := PhysicalScalarException.flip R.h R.hn
  rw [←E.tsum_eq (fun i => gaussian S (R.label i)*f (R.label i))]
  apply tsum_congr
  intro i
  rw [R.gaussianLabel S Sp]
  dsimp only [f]
  rw [R.divideLabel]
  have divVal : R.value (E i)=PhysicalCentralRows.physical R.x₀ R.h.natAbs i :=
    PhysicalScalarException.orientValue R i
  rw [divVal]
  congr 1
  simp only [Root.gaussianWeight,GaussianSlice.weight,GaussianSlice.pos,center,dividedWidth,divVal,
    PhysicalCentralRows.physical,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_natAbs,Int.cast_abs]
  push_cast
  rfl

theorem scalarWindowUpper (R : Root) {S : ℝ} (S1 : 1≤S) (z : ℕ) {A : ℝ} (Az : 0≤A)
    (flat : thetaError (S/R.q)≤1/2) :
    mean (fun j : ℤ => gaussian S j) (R.allowed.indicator (fun j => cofactorTest z (R.divide j)))≤
      (3/S)*(coreCount R z S A+4*(S/R.q)*tail A) := by
  have Sp := zero_lt_one.trans_le S1
  have hp : 0<(R.h.natAbs:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr R.hn)
  have qp : 0<(R.q:ℝ) := Int.cast_pos.mpr R.qpos
  have Tp : 0<dividedWidth R S := div_pos (mul_pos Sp hp) qp
  have width : dividedWidth R S/(R.h.natAbs:ℝ)=S/R.q := by
    unfold dividedWidth
    field_simp
  have sl := GaussianSlice.test (a:=(R.x₀:ℝ)) (c:=center R) Tp hp Az (width.symm ▸ flat)
    (fun i => cofactorTest z (PhysicalCentralRows.physical R.x₀ R.h.natAbs i))
    (fun i => (cofactorRange _ _).1) (fun i => (cofactorRange _ _).2)
  rw [width] at sl
  let count := coreCount R z S A+4*(S/R.q)*tail A
  have countz : 0≤count := add_nonneg (sum_nonneg (fun i _ => (cofactorRange _ _).1))
    (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg Sp.le qp.le)) (exp_pos _).le)
  unfold mean
  rw [numeratorReindex R Sp z]
  have low := (BoundedGaussian.coarseTotal S1).1
  change S/3≤∑' j : ℤ,gaussian S j at low
  have sumz : 0≤∑' j : ℤ,gaussian S j := tsum_nonneg (fun _ => (exp_pos _).le)
  have core : (∑' i : ℤ, GaussianSlice.weight (dividedWidth R S) R.h.natAbs R.x₀ (center R) i*
      cofactorTest z (PhysicalCentralRows.physical R.x₀ R.h.natAbs i))≤count := sl.2
  exact ((div_le_div_of_nonneg_right core sumz).trans
    (div_le_div_of_nonneg_left countz (by positivity : 0<S/3) low)).trans_eq (by dsimp [count]; ring)

/-- The actual fifth source root and homogeneous coefficient map,
with the full incoming-root mass in the original ideal probability. -/
theorem idealDiagonalWindow {n q y z M V P Q r : ℕ} [Fact q.Prime] {σ : ℝ} (sp : 1≤σ)
    (f : Fin ((n+2)+1)→ℤ) (q2 : 2<q) (qv : q≤V/2)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s)
    (A : ℝ) (Az : 0≤A) (S1 : 1≤scalarWidth n v σ) (fine : scalarError v σ<1)
    (flat : thetaError (scalarWidth n v σ/(q:ℝ))≤1/2) :
    let R := sourceRoot f q2 qv hq hr s hs hv
    let S := scalarWidth n v σ
    SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2) (sourcePointTest q z Q r f s v)≤
      ((1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1))*
        ((3/S)*(coreCount R z S A+4*(S/q)*tail A)) := by
  intro R S
  rw [idealPushforward sp f q2 qv hq hr s hs hv]
  let g := R.allowed.indicator (fun j => cofactorTest z (R.divide j))
  have range (j) : 0≤g j ∧ g j≤1 := by
    by_cases h : j∈R.allowed
    · simpa [g,h] using cofactorRange z (R.divide j)
    · simp [g,Set.indicator_of_notMem h]
  obtain ⟨_,bp,prim,_,_,_⟩ := sourcePointGeometry s hq hr hv
  have out := unrestrictedModel (n:=n) v ((Nat.zero_le _).trans_lt bp) prim sp fine g range
  have core := scalarWindowUpper R S1 z Az (by simpa only [R,sourceRoot,makeRoot,Int.cast_natCast] using flat)
  have bp' : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt bp)
  have ep : 0≤scalarError v σ := thetaErrorNonneg (div_pos (zero_lt_one.trans_le sp)
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos bp'))))
  have mult : 0≤(1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1) :=
    div_nonneg (pow_nonneg (by linarith only [ep]) _) (pow_nonneg (sub_nonneg.mpr fine.le) _)
  exact out.trans (mul_le_mul_of_nonneg_left core mult)

def exactEndpoint (R : Root) (S A : ℝ) : ℕ :=
  ⌈|center R|+2*(A*dividedWidth R S)+3⌉₊

theorem reflectedEndpoint {c d : ℝ} (dp : 0≤d) (a : ℝ) (ac : |a|=|c|) :
    PhysicalCentralRows.start a d+PhysicalCentralRows.length d≤⌈|c|+2*d+3⌉₊ := by
  have low : a-d≤|c| := by linarith only [le_abs_self a, ac, dp]
  have floor := Nat.floor_mono low
  have pre : PhysicalCentralRows.start a d≤⌊|c|⌋₊ := (Nat.sub_le _ _).trans floor
  have cast : (PhysicalCentralRows.start a d:ℝ)≤|c| :=
    (Nat.cast_le.mpr pre).trans (Nat.floor_le (abs_nonneg _))
  have take := Nat.ceil_lt_add_one (show 0≤2*d by positivity)
  have size : ((PhysicalCentralRows.start a d+PhysicalCentralRows.length d:ℕ):ℝ)≤|c|+2*d+3 := by
    simp only [PhysicalCentralRows.length,Nat.cast_add,Nat.cast_ofNat]
    linarith only [cast,take]
  exact Nat.cast_le.mp (size.trans (Nat.le_ceil _))

theorem dividedUnit (R : Root) (unit : IsCoprime R.F R.h) : IsCoprime R.x₀ R.h := by
  obtain ⟨u,v,eq⟩ := unit
  refine ⟨u*R.q,v-u*R.j₀,?_⟩
  linear_combination eq-u*R.base

theorem reflectedUnit (R : Root) (unit : IsCoprime R.F R.h) (v : ℤ)
    (sign : v=R.x₀ ∨ v= -R.x₀) :
    (PhysicalCentralRows.residue v R.h.natAbs).Coprime R.h.natAbs := by
  have hp := Int.natAbs_pos.mpr R.hn
  have cop := Int.isCoprime_iff_gcd_eq_one.mp (dividedUnit R unit)
  change R.x₀.natAbs.gcd R.h.natAbs=1 at cop
  change ((v:ZMod R.h.natAbs).val).gcd R.h.natAbs=1
  rw [PhysicalCommonContent.residueGcd _ _ hp (dvd_refl _) v]
  obtain rfl|rfl := sign
  · exact cop
  · simpa only [Int.natAbs_neg] using cop

theorem progressionPrefix (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(z h x len a X : ℕ),0<h → x+len≤X → a.Coprime h →
      (∑v∈ProgressionSieve.progression (x+1) len h a,ScalarPopulations.ordinary z v)≤
        (SmoothIntervals.smoothCount z X:ℝ)/h.totient+2*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ) := by
  obtain ⟨C,cz,raw⟩ := PhysicalSignedPhase.rawPhase grh
  refine ⟨C,cz,?_⟩
  intro z h x len a X hp cap unit
  have base := (abs_le.mp (raw z x len h a PhysicalSignedPhase.Test.ordinary hp)).2
  have dg : a.gcd h=1 := unit.gcd_eq_one
  rw [dg,Nat.div_one] at base
  let A := PhasePooling.pool (x+1) len h 1
  have pool : (∑v∈A,ScalarPopulations.ordinary z v)≤SmoothIntervals.smoothCount z X := by
    have sub : A.filter (SmoothIntervals.smooth z)⊆Nat.smoothNumbersUpTo X (z+1) := by
      intro v hv
      obtain ⟨ha,hs⟩ := mem_filter.mp hv
      have vr := (mem_Ico.mp (mem_filter.mp ha).1).2
      exact Nat.mem_smoothNumbersUpTo.mpr ⟨by omega,hs⟩
    unfold ScalarPopulations.ordinary
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one,SmoothIntervals.smoothCount]
    exact_mod_cast card_le_card sub
  have Ccap :
      PhysicalSignedPhase.discrepancy (PhysicalSignedPhase.Test.ordinary (y:=z)) C h x len≤
        2*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ) := by
    have e : (1/2+1/32:ℝ)=17/32 := by norm_num
    have cp := Real.rpow_le_rpow (Nat.cast_nonneg (x+len)) (Nat.cast_le.mpr cap)
      (by norm_num : (0:ℝ)≤17/32)
    simp only [PhysicalSignedPhase.discrepancy,PhysicalSignedPhase.Test.surcharge,SmoothPrefixTransfer.loss,e,mul_one]
    exact (mul_le_mul_of_nonneg_left cp (by positivity)).trans_eq (by ring)
  have H := add_le_add (div_le_div_of_nonneg_right pool (Nat.cast_nonneg h.totient)) Ccap
  have t := (sub_le_iff_le_add.mp base)
  exact (t.trans_eq (add_comm _ _)).trans H

theorem coreFromGRH (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(R : Root) (z : ℕ) {S A : ℝ},0<S → 0≤A → IsCoprime R.F R.h →
      let h := R.h.natAbs
      let X := exactEndpoint R S A
      coreCount R z S A≤2*(SmoothIntervals.smoothCount z X:ℝ)/h.totient+
        4*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ) := by
  obtain ⟨C,cz,raw⟩ := progressionPrefix grh
  refine ⟨C,cz,?_⟩
  intro R z S A Sp Az unit h X
  let T := dividedWidth R S
  let c := center R
  let d := A*T
  let U := GaussianSlice.window T h R.x₀ c A
  have hp : 0<h := Int.natAbs_pos.mpr R.hn
  have Tp : 0<T := div_pos (mul_pos Sp (Nat.cast_pos.mpr hp)) (Int.cast_pos.mpr R.qpos)
  have inside (i : ℤ) (hi : i∈U) : |(PhysicalCentralRows.physical R.x₀ h i:ℝ)-c|≤d := by
    have b := (GaussianSlice.windowIff (s:=T) (h:=(h:ℝ)) (a:=(R.x₀:ℝ)) (c:=c) (R:=A)
      (Nat.cast_pos.mpr hp) i).mp hi
    simpa only [PhysicalCentralRows.physical,Int.cast_add,Int.cast_mul,Int.cast_natCast,GaussianSlice.pos,d] using b
  have reflected := PhysicalCentralRows.reflected (PhysicalSignedPhase.Test.ordinary (y:=z)) hp R.x₀ U c d inside
  have d0 : 0≤d := mul_nonneg Az Tp.le
  have left := raw z h (PhysicalCentralRows.start c d) (PhysicalCentralRows.length d)
    (PhysicalCentralRows.residue R.x₀ h) X hp (reflectedEndpoint d0 c rfl)
    (reflectedUnit R unit _ (Or.inl rfl))
  have right := raw z h (PhysicalCentralRows.start (-c) d) (PhysicalCentralRows.length d)
    (PhysicalCentralRows.residue (-R.x₀) h) X hp (reflectedEndpoint d0 (-c) (abs_neg c))
    (reflectedUnit R unit _ (Or.inr rfl))
  exact (reflected.trans (add_le_add left right)).trans_eq (by ring)

/-- The bound for one actual source point uses the true period
`2|Qa-rb|` and includes the root probability on the original law. -/
theorem idealDiagonalFromGRH (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀{n q y z M V P Q r : ℕ} [Fact q.Prime] {σ : ℝ} (f : Fin ((n+2)+1)→ℤ)
      (q2 : 2<q) (qv : q≤V/2) (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q)
      (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) (A : ℝ),
      let R := sourceRoot f q2 qv hq hr s hs hv
      let S := scalarWidth n v σ
      let h := R.h.natAbs
      let X := exactEndpoint R S A
      1≤σ → 0≤A → 1≤S → scalarError v σ<1 → thetaError (S/(q:ℝ))≤1/2 →
      IsCoprime (FieldIncidences.evaluation f v) (multiplier Q r v) →
      SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2) (sourcePointTest q z Q r f s v)≤
        ((1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1))*
          ((3/S)*(2*(SmoothIntervals.smoothCount z X:ℝ)/h.totient+
            4*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)+4*(S/q)*tail A)) := by
  obtain ⟨C,cz,count⟩ := coreFromGRH grh
  refine ⟨C,cz,?_⟩
  intro n q y z M V P Q r qq σ f q2 qv hq hr s hs v hv A R S h X σp Az S1 fine flat unit
  have upper := idealDiagonalWindow (z:=z) σp f q2 qv hq hr s hs hv A Az S1 fine flat
  have Sp : 0<S := zero_lt_one.trans_le S1
  have core := count R z Sp Az unit
  obtain ⟨_,bp,_,_,_,_⟩ := sourcePointGeometry s hq hr hv
  have bp' : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt bp)
  have ep : 0≤scalarError v σ := thetaErrorNonneg (div_pos (zero_lt_one.trans_le σp)
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos bp'))))
  have ratio : 0≤(1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1) :=
    div_nonneg (pow_nonneg (by linarith only [ep]) _) (pow_nonneg (sub_nonneg.mpr fine.le) _)
  exact upper.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left core _) (div_nonneg (by norm_num) Sp.le)) ratio)

/-- The endpoint, totient, smooth density, arithmetic error, lattice
comparison and Gaussian tail margins give the polynomial diagonal
price by direct substitution into the previous formula. -/
theorem diagonalPrice {z X h q : ℕ} {S A C c L B ε : ℝ}
    (qp : 0<q) (hp : 0<h) (Sp : 0<S) (cz : 0≤c) (Lz : 0≤L) (Bz : 0≤B)
    (ε0 : 0≤ε) (ε2 : ε≤2)
    (endpoint : (X:ℝ)≤L*(S*h/q)) (totient : (h:ℝ)≤B*h.totient)
    (density : (SmoothIntervals.smoothCount z X:ℝ)≤c*X)
    (error : 4*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)≤S*c/q)
    (tailBound : tail A≤c) :
    ε*((3/S)*(2*(SmoothIntervals.smoothCount z X:ℝ)/h.totient+
      4*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)+4*(S/q)*tail A))≤(12*L*B+30)*c/q := by
  have Φp : 0<(h.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have ev : (SmoothIntervals.smoothCount z X:ℝ)/h.totient≤L*B*(S*c/q) := by
    have head := (div_le_div_of_nonneg_right (density.trans (mul_le_mul_of_nonneg_left endpoint cz)) Φp.le)
    have cmp := (div_le_iff₀ Φp).mpr totient
    have qz : 0≤L*(S*c/q) := mul_nonneg Lz (div_nonneg (mul_nonneg Sp.le cz) qr.le)
    calc
      _ ≤ c*(L*(S*h/q))/h.totient := head
      _ = L*(S*c/q)*(h/h.totient) := by ring
      _ ≤ L*(S*c/q)*B := mul_le_mul_of_nonneg_left cmp qz
      _ = _ := by ring
  have tl := (mul_le_mul_of_nonneg_left tailBound (by positivity : 0≤4*(S/(q:ℝ)))).trans_eq
    (show 4*(S/(q:ℝ))*c=4*(S*c/q) by ring)
  have part :
      2*(SmoothIntervals.smoothCount z X:ℝ)/h.totient+
        4*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)+4*(S/q)*tail A≤(2*L*B+5)*(S*c/q) := by
    rw [mul_div_assoc]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ev (by norm_num : (0:ℝ)≤2)) error) tl).trans_eq
      (by ring)
  have nz : 0≤(3/S)*((2*L*B+5)*(S*c/q)) := by positivity
  calc
    _ ≤ ε*((3/S)*((2*L*B+5)*(S*c/q))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left part (by positivity)) ε0
    _ ≤ 2*((3/S)*((2*L*B+5)*(S*c/q))) := mul_le_mul_of_nonneg_right ε2 nz
    _ = _ := by field_simp [Sp.ne'] <;> ring

def rationalHeight (Q r : ℕ) (v : ℕ×ℕ) : ℕ := r*v.2-Q*v.1

theorem heightData {q y M V P Q r : ℕ} (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) :
    0<rationalHeight Q r v ∧
      Q*v.1+rationalHeight Q r v=r*v.2 ∧ 8*rationalHeight Q r v≤M*V := by
  obtain ⟨_,hn,eq,_⟩ := mem_filter.mp hv
  obtain ⟨p,ph,hm⟩ := mem_biUnion.mp hn
  obtain ⟨k,hk,eq₀⟩ := mem_image.mp hm
  have pp := (sourcePrimeData ph).1.pos
  have data := tagData pp hk
  have e : p*k=rationalHeight Q r v := eq₀.trans (by simp [PhysicalRationalHistogram.numerator,rationalHeight])
  have hp : 0<rationalHeight Q r v := e ▸ Nat.mul_pos pp data.1
  refine ⟨hp,?_,e ▸ data.2.2.1⟩
  simpa [PhysicalRationalHistogram.numerator,rationalHeight] using eq

theorem denominatorHeight {q y M V P Q r : ℕ} (Vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q)
    {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    v.2.Coprime (rationalHeight Q r v) := by
  have ⟨ap,ab,_,_,hb,_⟩ := sourcePointGeometry s hQ hr hv
  have pb := (denominatorData hb).1
  letI : Fact v.2.Prime := ⟨pb⟩
  have bQ := (denominatorLe hb).trans_lt (Vc.trans_lt (fieldPrimeData hQ).2.1)
  have qn : (Q:ZMod v.2)≠0 := FifthWindowCase.primeUnit (fieldPrimeData hQ).1 bQ
  have an : (v.1:ZMod v.2)≠0 := fun h =>
    (not_le.mpr ab) (Nat.le_of_dvd ap ((ZMod.natCast_eq_zero_iff _ _).mp h))
  apply pb.coprime_iff_not_dvd.mpr
  intro dv
  have h := congrArg (fun a : ℕ => (a:ZMod v.2)) (heightData s hv).2.1
  push_cast at h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr dv,ZMod.natCast_self,add_zero,mul_zero] at h
  exact mul_ne_zero qn an h

theorem homogeneousScale {R : Type*} [CommSemiring R] {d : ℕ}
    (f : Fin (d+1)→R) (a b u : R) :
    ProjectiveRoots.homogeneous f (u*a) (u*b)=u^d*ProjectiveRoots.homogeneous f a b := by
  unfold ProjectiveRoots.homogeneous
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have eq : u^d=u^i.val*u^(d-i.val) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  rw [mul_pow,mul_pow,eq]
  ac_rfl

theorem castEvaluation {d g : ℕ} (f : Fin (d+1)→ℤ) (v : ℕ×ℕ) :
    (FieldIncidences.evaluation f v:ZMod g)=
      ProjectiveRoots.homogeneous (fun i => (f i:ZMod g)) (v.1:ZMod g) (v.2:ZMod g) := by
  simp only [FieldIncidences.evaluation,ProjectiveRoots.homogeneous,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

/-- At the scheduled balanced semiprime input, the base-field value
is a unit at the actual scalar period. The parity test is the
irreducible binary reduction at a primitive point. -/
theorem sourceBaseUnit {d q y M V P Q r A B : ℕ} (a : A.Prime) (b : B.Prime)
    (sizeA : M*V<8*A) (sizeB : M*V<8*B) (Vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (f : Fin (d+1)→ℤ)
    (anchor : FieldIncidences.evaluation f (r,Q)=(A*B:ℕ))
    (parity : IsCoprime (FieldIncidences.evaluation f v) (2:ℤ)) :
    IsCoprime (FieldIncidences.evaluation f v) (multiplier Q r v) := by
  let g := rationalHeight Q r v
  let F := FieldIncidences.evaluation f v
  have ⟨gp,geq,size⟩ := heightData s hv
  have ga : g<A := by omega
  have gb : g<B := by omega
  have nc : (A*B).Coprime g := Nat.coprime_mul_iff_left.mpr
    ⟨a.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt gp ga),
     b.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt gp gb)⟩
  have bv := denominatorHeight Vc hQ hr s hv
  have reg : (Q:ZMod g)*(v.1:ZMod g)=(r:ZMod g)*v.2 := by
    have h := congrArg (fun a : ℕ => (a:ZMod g)) geq
    push_cast at h
    simpa only [ZMod.natCast_self,add_zero] using h
  have lifted :
      (Q:ZMod g)^d*(F:ZMod g)=(v.2:ZMod g)^d*(FieldIncidences.evaluation f (r,Q):ZMod g) := by
    dsimp only [F]
    rw [castEvaluation,castEvaluation,←homogeneousScale,←homogeneousScale,reg]
    dsimp only [Prod.fst,Prod.snd]
    rw [mul_comm (Q:ZMod g) v.2,mul_comm (r:ZMod g) v.2]
  have dc : ((g:ℤ)∣(Q:ℤ)^d*F-(v.2:ℤ)^d*(A*B:ℕ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [lifted,anchor]
    push_cast
    ring
  obtain ⟨k,hk⟩ := dc
  have weighted : IsCoprime ((v.2:ℤ)^d*(A*B:ℕ)) (g:ℤ) :=
    (bv.isCoprime.pow_left).mul_left nc.isCoprime
  obtain ⟨u,w,eq⟩ := weighted
  have unit : IsCoprime F (g:ℤ) := by
    refine ⟨u*(Q:ℤ)^d,w-u*k,?_⟩
    linear_combination eq+u*hk
  have mh : multiplier Q r v=-(2*(g:ℤ)) := by
    have z : (Q:ℤ)*v.1+(g:ℤ)=(r:ℤ)*v.2 := by exact_mod_cast geq
    unfold multiplier
    linarith only [z]
  rw [mh]
  exact (parity.mul_right unit).neg_right

set_option maxRecDepth 4096 in
/-- Specialize the scalar estimate to the prescribed fifth-source
width, the level-one smoothness cutoff and the input bit-length radius.
Every remaining comparison is deterministic in its displayed endpoints. -/
theorem fifthDiagonalAtScales (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀{N n q y M V P Q r P₁ P₂ : ℕ} [Fact q.Prime] {σ : ℝ} (f : Fin ((n+2)+1)→ℤ)
      (q2 : 2<q) (qv : q≤V/2)
      (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
      {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s)
      (c L B : ℝ),
      let R := sourceRoot f q2 qv hq hr s hs hv
      let S := scalarWidth n v σ
      let h := R.h.natAbs
      let X := exactEndpoint R S N.size
      n+2=FifthWindowCase.mainDegree N → V=FifthWindowCase.parentV N →
      P₁.Prime → P₂.Prime → P₁*P₂=N → M*V<8*P₁ → M*V<8*P₂ →
      V≤3*M/4 → FieldIncidences.evaluation f (r,Q)=(N:ℤ) →
      IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) →
      1≤σ → 1≤S → scalarError v σ<1 → thetaError (S/(q:ℝ))≤1/2 →
      (1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1)≤2 →
      0≤c → 0≤L → 0≤B →
      (X:ℝ)≤L*(S*h/q) → (h:ℝ)≤B*h.totient →
      (SmoothIntervals.smoothCount (FifthWindowCase.childY N) X:ℝ)≤c*X →
      4*C*(h:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)≤S*c/q → tail (N.size:ℝ)≤c →
      SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2)
        (sourcePointTest q (FifthWindowCase.childY N) Q r f s v)≤(12*L*B+30)*c/q := by
  obtain ⟨C,cz,diagonal⟩ := idealDiagonalFromGRH grh
  refine ⟨C,cz,?_⟩
  intro N n q y M V P Q r P₁ P₂ qq σ f q2 qv hq hr s hs v hv c L B R S h X
    _degree _width p₁ p₂ eq size₁ size₂ Vc anchor parity σp S1 fine flat eg cz' Lz Bz Xt hh density error tail
  have unit := sourceBaseUnit p₁ p₂ size₁ size₂ Vc hq hr s hv f
    (by simpa only [eq] using anchor) parity
  have actu := diagonal (n:=n) (q:=q) (y:=y) (M:=M) (V:=V) (P:=P)
    (z:=FifthWindowCase.childY N) f q2 qv hq hr s hs hv (N.size:ℝ)
    (show 1≤σ from σp) (Nat.cast_nonneg _) S1 fine flat unit
  obtain ⟨_,bp,_,_,_,_⟩ := sourcePointGeometry s hq hr hv
  have bp' : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt bp)
  have ep : 0≤scalarError v σ := thetaErrorNonneg (div_pos (zero_lt_one.trans_le σp)
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos bp'))))
  have ratio : 0≤(1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1) :=
    div_nonneg (pow_nonneg (by linarith only [ep]) _) (pow_nonneg (sub_nonneg.mpr fine.le) _)
  have hp : 0<h := Int.natAbs_pos.mpr R.hn
  exact actu.trans (diagonalPrice qq.out.pos hp (zero_lt_one.trans_le S1) cz' Lz Bz ratio eg Xt hh density error tail)

def pairTarget (n : ℕ) (v w : ℕ×ℕ) (c : Fin (n+2)→ℤ) : ℤ×ℤ :=
  (ScalarCoefficientPlane.target n v.1 v.2 c,ScalarCoefficientPlane.target n w.1 w.2 c)

theorem pairTargetRational (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (v w : ℕ×ℕ)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (c : Fin (n+2)→ℤ) :
    ((pairTarget n v w c).1/(g.b:ℚ)^(n+1),(pairTarget n v w c).2/(g.B:ℚ)^(n+1))=
      BinaryCoefficientLaw.target (n:=n) g c := by
  unfold pairTarget
  rw [←av,←bv,←aw,←bw]
  exact (CoefficientPhaseLattice.physicalTarget g n c).symm

theorem affineResidue (R : Root) (j : ℤ) :
    j∈R.allowed ↔ R.q∣j-R.j₀ := by
  rw [R.support]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,by unfold Root.label; ring⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,by unfold Root.label; linarith only [hi]⟩

/-- Two actual points in one incoming slope use the same coefficient
vector and the same root mask. -/
theorem idealPairPushforward {n q y z M V P Q r : ℕ} [Fact q.Prime] {σ : ℝ} (sp : 1≤σ)
    (f : Fin ((n+2)+1)→ℤ) (q2 : 2<q) (qv : q≤V/2)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    {v w : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s) :
    let R := sourceRoot f q2 qv hq hr s hs hv
    let U := sourceRoot f q2 qv hq hr s hs hw
    SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2)
      (fun xs => sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs)=
      FibreWeights.mean (CoefficientLaw.mass (CoefficientLaw.raw σ) (pairTarget n v w))
        (fun t => if t.1∈R.allowed then cofactorTest z (R.divide t.1)*cofactorTest z (U.divide t.2) else 0) := by
  intro R U
  let t := pairTarget n v w
  let tester (j : ℤ×ℤ) := if j.1∈R.allowed then
    cofactorTest z (R.divide j.1)*cofactorTest z (U.divide j.2) else 0
  have prodRange {a b : ℝ} (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) : 0≤a*b ∧ a*b≤1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩
  have range (j : ℤ×ℤ) : |tester j|≤1 := by
    by_cases h : j.1∈R.allowed
    · have p := prodRange (cofactorRange z (R.divide j.1)) (cofactorRange z (U.divide j.2))
      simpa only [tester,h,if_true,abs_of_nonneg p.1] using p.2
    · simp only [tester,h,if_false,abs_zero,zero_le_one]
  have same (c : Fin (n+2)→ℤ) : (t c).1∈R.allowed ↔ (t c).2∈U.allowed := by
    let F := sampledForm Q r f (VectorCoefficientLaw.listed c)
    have first : FieldIncidences.evaluation F v=R.F+R.h*(t c).1 := listedObservation f v c
    have second : FieldIncidences.evaluation F w=U.F+U.h*(t c).2 := listedObservation f w c
    change (q:ℤ)∣R.F+R.h*(t c).1 ↔ (q:ℤ)∣U.F+U.h*(t c).2
    rw [←first,←second,Int.ofNat_dvd_left,Int.ofNat_dvd_left]
    change q∣FieldIncidences.norm F v ↔ q∣FieldIncidences.norm F w
    rw [
      FieldIncidences.rootAtSlope F v (denominatorUnit qv hq hr s hv),
      FieldIncidences.rootAtSlope F w (denominatorUnit qv hq hr s hw),
      pointSlope qv hq hr s hv,pointSlope qv hq hr s hw]
  have obs (c : Fin (n+2)→ℤ) :
      sourcePointTest q z Q r f s v (VectorCoefficientLaw.listed c)*
        sourcePointTest q z Q r f s w (VectorCoefficientLaw.listed c)=tester (t c) := by
    have pv := pointTestAtEvaluation (z:=z) f q2 qv hq hr s hs hv c
    have pw := pointTestAtEvaluation (z:=z) f q2 qv hq hr s hs hw c
    change sourcePointTest q z Q r f s v (VectorCoefficientLaw.listed c)=
      R.allowed.indicator (fun j => cofactorTest z (R.divide j)) (t c).1 at pv
    change sourcePointTest q z Q r f s w (VectorCoefficientLaw.listed c)=
      U.allowed.indicator (fun j => cofactorTest z (U.divide j)) (t c).2 at pw
    rw [pv,pw]
    by_cases h : (t c).1∈R.allowed
    · simp [tester,Set.indicator_of_mem h,Set.indicator_of_mem ((same c).mp h),h]
    · simp [tester,Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (same c).mpr h),h]
  have massSum := CoefficientLaw.summable (k:=n+2) sp
  have nz (xs : Fin (n+2)→ℤ) : 0≤CoefficientLaw.raw σ xs := (exp_pos _).le
  rw [VectorCoefficientLaw.physical sp _ _ (fun xs => prodRange (sourcePointUnit f s v xs) (sourcePointUnit f s w xs))]
  unfold FibreWeights.mean
  have num := (CoefficientLaw.regroup t _ massSum nz tester range).tsum_eq
  have den := (CoefficientLaw.regroup t _ massSum nz (fun _ => 1) (fun _ => by norm_num)).tsum_eq
  simp only [mul_one] at den
  rw [den,num]
  congr 1
  exact tsum_congr (fun c => congrArg (fun x => CoefficientLaw.raw σ c*x) (obs c))

/-- The geometry for the actual source pair, including the relevant
primitive linear kernels and the exact nonzero determinant. -/
theorem actualPairGeometry {q y M V P Q r : ℕ} (hq : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) {v w : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s)
    (hw : w∈sourcePoints q y M V P Q r s) (vw : v≠w) {σ : ℝ} (σp : 1≤σ)
    (flat : thetaError (σ/(sqrt 6*(V:ℝ)^2))<1) :
    ∃ g : BinaryCoefficientLaw.Geometry,
      g.a=(v.1:ℤ) ∧ g.b=(v.2:ℤ) ∧ g.A=(w.1:ℤ) ∧ g.B=(w.2:ℤ) ∧ g.σ=σ ∧ g.width=V := by
  obtain ⟨_,vb,vc,_,vd,_⟩ := sourcePointGeometry s hq hr hv
  obtain ⟨_,wb,wc,_,wd,_⟩ := sourcePointGeometry s hq hr hw
  obtain ⟨u₁,u₂,one⟩ := vc.isCoprime
  obtain ⟨u₃,u₄,two⟩ := wc.isCoprime
  have bp := (Nat.zero_le _).trans_lt vb
  have cp := (Nat.zero_le _).trans_lt wb
  have vp := bp.trans_le (denominatorLe vd)
  have bound {a : ℕ} (le : a≤V) : |((a:ℤ):ℝ)|≤V := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg a)]
    exact Nat.cast_le.mpr le
  refine ⟨⟨v.1,v.2,w.1,w.2,u₁,u₂,u₃,u₄,Int.natCast_ne_zero.mpr bp.ne',
      Int.natCast_ne_zero.mpr cp.ne',one,two,(sourcePairDeterminant s hq hr hv hw vw).1,
      σ,V,σp,Nat.cast_pos.mpr vp,bound (vb.le.trans (denominatorLe vd)),
      bound (denominatorLe vd),bound (wb.le.trans (denominatorLe wd)),bound (denominatorLe wd),flat⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pairAllowedResidue (g : BinaryCoefficientLaw.Geometry) (n : ℕ)
    (ρ : CoefficientPhaseLattice.Root g n) (c : Fin (n+2)→ℤ) :
    BinaryCoefficientLaw.target g c∈CoefficientPhaseLattice.allowed g n ρ ↔
      ρ.q∣CoefficientPhaseLattice.left g n c-CoefficientPhaseLattice.left g n ρ.base := by
  open CoefficientPhaseLattice in
  rw [physicalTarget]
  have hb : (g.b:ℚ)^(n+1)≠0 := pow_ne_zero _ (Int.cast_ne_zero.mpr g.hb)
  constructor
  · rintro ⟨i,hi⟩
    have eq : left g n c=leftAt g n ρ i := by exact_mod_cast (div_left_inj' hb).mp hi
    exact ⟨i,by rw [eq]; unfold leftAt; ring⟩
  · rintro ⟨i,hi⟩
    have eq : left g n c=leftAt g n ρ i := by unfold leftAt; linarith only [hi]
    exact ⟨i,by change (left g n c:ℚ)/_=(leftAt g n ρ i:ℚ)/_;rw [eq]⟩

/-- The joint arithmetic coset is the actual source root, and its
second lattice period is the actual determinant divided by the prime. -/
theorem actualPairCoset {n q y M V P Q r : ℕ} [Fact q.Prime]
    (f : Fin ((n+2)+1)→ℤ) (q2 : 2<q) (qv : q≤V/2)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    {v w : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s)
    (hw : w∈sourcePoints q y M V P Q r s) (vw : v≠w)
    (g : BinaryCoefficientLaw.Geometry) (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ))
    (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ)) :
    let R := sourceRoot f q2 qv hq hr s hs hv
    ∃ρ : CoefficientPhaseLattice.Root g n,ρ.q=(q:ℤ) ∧ ρ.k=sourceDet v w/(q:ℤ) ∧
      ∀c : Fin (n+2)→ℤ,BinaryCoefficientLaw.target g c∈CoefficientPhaseLattice.allowed g n ρ ↔
        (pairTarget n v w c).1∈R.allowed := by
  intro R
  obtain ⟨c₀,cEq⟩ := ScalarCoefficientPlane.targetOnto n g.a g.b g.u g.v g.hb g.first R.j₀
  have detEq : PairGeometry.det g.a g.b g.A g.B=sourceDet v w := by
    simp only [PairGeometry.det,av,bv,aw,bw,sourceDet]
  have dv := (sourcePairDeterminant s hq hr hv hw vw).2
  let ρ : CoefficientPhaseLattice.Root g n :=
    ⟨q,sourceDet v w/(q:ℤ),Int.natCast_pos.mpr (Fact.out : q.Prime).pos,
      detEq.trans (Int.mul_ediv_cancel' dv).symm,c₀⟩
  refine ⟨ρ,rfl,rfl,?_⟩
  intro c
  rw [pairAllowedResidue g n ρ c,affineResidue R]
  change (q:ℤ)∣ScalarCoefficientPlane.target n g.a g.b c-ScalarCoefficientPlane.target n g.a g.b c₀ ↔
    (q:ℤ)∣(pairTarget n v w c).1-R.j₀
  rw [cEq,av,bv]
  rfl

def pairAllowed (R : Root) : Set (ℤ×ℤ) := {j | j.1∈R.allowed}

def pairCofactorTest (R U : Root) (z : ℕ) (j : ℤ×ℤ) : ℝ :=
  cofactorTest z (R.divide j.1)*cofactorTest z (U.divide j.2)

theorem pairCofactorRange (R U : Root) (z : ℕ) (j : ℤ×ℤ) :
    0≤pairCofactorTest R U z j ∧ pairCofactorTest R U z j≤1 := by
  obtain ⟨x0,x1⟩ := cofactorRange z (R.divide j.1)
  obtain ⟨y0,y1⟩ := cofactorRange z (U.divide j.2)
  exact ⟨mul_nonneg x0 y0,(mul_le_mul x1 y1 y0 zero_le_one).trans_eq (one_mul 1)⟩

theorem pairRootFactor {n q y z M V P Q r : ℕ} [Fact q.Prime] {σ : ℝ} (sp : 1≤σ)
    (f : Fin ((n+2)+1)→ℤ) (q2 : 2<q) (qv : q≤V/2)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    {v w : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s) :
    let R := sourceRoot f q2 qv hq hr s hs hv
    let U := sourceRoot f q2 qv hq hr s hs hw
    let t := pairTarget n v w
    SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2)
      (fun xs => sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs)=
      mean (CoefficientLaw.mass (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2))
        (R.allowed.indicator (fun _ => 1)) *
      conditioned (CoefficientLaw.raw σ) t (pairAllowed R) (pairCofactorTest R U z) := by
  intro R U t
  let T := pairAllowed R
  let g := pairCofactorTest R U z
  let t₁ := ScalarCoefficientPlane.target n v.1 v.2
  have pair := idealPairPushforward (z:=z) sp f q2 qv hq hr s hs hv hw
  change _=mean (CoefficientLaw.mass (CoefficientLaw.raw σ) t) (T.indicator g) at pair
  rw [pair]
  let a := CoefficientLaw.raw (k:=n+2) σ
  have sa := CoefficientLaw.summable (k:=n+2) sp
  have az (c : Fin (n+2)→ℤ) : 0≤a c := (exp_pos _).le
  have g1 (j : ℤ×ℤ) : |T.indicator g j|≤1 := by
    by_cases h : j∈T
    · rw [Set.indicator_of_mem h,abs_of_nonneg (pairCofactorRange R U z j).1]
      exact (pairCofactorRange R U z j).2
    · simp [Set.indicator_of_notMem h]
  have root1 (j : ℤ) : |R.allowed.indicator (fun _ => (1:ℝ)) j|≤1 := by
    by_cases h : j∈R.allowed <;> simp [Set.indicator,h]
  have eqObservation (c : Fin (n+2)→ℤ) :
      R.allowed.indicator (fun _ => (1:ℝ)) (t₁ c)=T.indicator (fun _ => (1:ℝ)) (t c) := by
    by_cases h : t₁ c∈R.allowed
    · have m : t c∈T := h
      simp [Set.indicator_of_mem h,Set.indicator_of_mem m]
    · have m : t c∉T := h
      simp [Set.indicator_of_notMem h,Set.indicator_of_notMem m]
  have num := (CoefficientLaw.regroup t a sa az (T.indicator g) g1).tsum_eq
  have rootNum := (CoefficientLaw.regroup t₁ a sa az (R.allowed.indicator (fun _ => 1)) root1).tsum_eq
  have den := (CoefficientLaw.regroup t a sa az (fun _ => 1) (fun _ => by norm_num)).tsum_eq
  have den₁ := (CoefficientLaw.regroup t₁ a sa az (fun _ => 1) (fun _ => by norm_num)).tsum_eq
  simp only [mul_one] at den den₁
  obtain ⟨_,bp,vc,_,_,_⟩ := sourcePointGeometry s hq hr hv
  obtain ⟨u,w₀,bez⟩ := vc.isCoprime
  have bpos : 0<(v.2:ℤ) := Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt bp)
  obtain ⟨c₀,hit⟩ := ScalarCoefficientPlane.targetOnto n v.1 v.2 u w₀ bpos.ne' bez R.j₀
  have h₀ : t c₀∈T := by
    change t₁ c₀∈R.allowed
    change t₁ c₀=R.j₀ at hit
    rw [hit]
    exact ⟨R.x₀,R.base⟩
  let p := fun c => a c*T.indicator (fun _ => (1:ℝ)) (t c)
  have pz (c : Fin (n+2)→ℤ) : 0≤p c := by
    by_cases h : t c∈T <;> simp [p,Set.indicator,h,az]
  have ps : Summable p := CoefficientLaw.boundedMul sa az _
    (fun c => (eqObservation c) ▸ root1 (t₁ c))
  have ap : 0<a c₀ := exp_pos _
  have pp : 0<∑'c,p c := FibreWeights.positive ps pz (j:=c₀)
    (by simpa only [p,Set.indicator_of_mem h₀,mul_one] using ap)
  have total : 0<∑'c,a c := FibreWeights.positive sa az ap
  unfold mean conditioned
  rw [num,den,rootNum,den₁]
  simp_rw [eqObservation]
  change _=(∑'c,p c)/(∑'c,a c)*((∑'c,a c*T.indicator g (t c))/(∑'c,p c))
  field_simp [pp.ne',total.ne']

theorem idealRootMassBound {n : ℕ} (v : ℕ×ℕ) (vb : 0<v.2) (prim : v.1.Coprime v.2)
    (R : Root) {σ : ℝ} (σp : 1≤σ) (S1 : 1≤scalarWidth n v σ)
    (fine : scalarError v σ<1) (flat : thetaError (scalarWidth n v σ/(R.q:ℝ))≤1/2)
    (tilt : (1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1)≤2) :
    mean (CoefficientLaw.mass (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2))
      (R.allowed.indicator (fun _ => 1))≤12/(R.q:ℝ) := by
  let S := scalarWidth n v σ
  let g := R.allowed.indicator (fun _ => (1:ℝ))
  have Sp : 0<S := zero_lt_one.trans_le S1
  have qp : 0<(R.q:ℝ) := Int.cast_pos.mpr R.qpos
  have l (j) : 0≤g j ∧ g j≤1 := by
    by_cases h : j∈R.allowed <;> simp [g,Set.indicator,h]
  have outer := unrestrictedModel (n:=n) v vb prim σp fine g l
  have high := (GaussianSlice.scaleBounds Sp qp (R.j₀:ℝ) 0 flat).2.2
  have trans :
      mean (fun j : ℤ => gaussian S j) g ≤6/(R.q:ℝ) := by
    unfold mean
    have adj (j : ℤ) : gaussian S j*g j=R.allowed.indicator (fun j : ℤ => gaussian S j) j := by
      by_cases h : j∈R.allowed <;> simp [g,Set.indicator,h]
    simp_rw [adj]
    rw [R.support,←_root_.tsum_subtype,tsum_range (fun j : ℤ => gaussian S j) R.labelInj]
    have eq (i : ℤ) : gaussian S (R.label i)=GaussianSlice.weight S R.q R.j₀ 0 i := by
      simp [Root.label,GaussianSlice.weight,GaussianSlice.pos]
    simp_rw [eq]
    have low := (BoundedGaussian.coarseTotal S1).1
    change S/3≤∑' j : ℤ,gaussian S j at low
    have dz : 0≤∑' j : ℤ,gaussian S j := tsum_nonneg (fun _ => (exp_pos _).le)
    exact ((div_le_div_of_nonneg_right high dz).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<S/3) low)).trans_eq (by
        field_simp [Sp.ne',qp.ne'] <;> ring)
  have mz : 0≤mean (fun j : ℤ => gaussian S j) g :=
    div_nonneg (tsum_nonneg (fun j => mul_nonneg (exp_pos _).le (l j).1)) (tsum_nonneg (fun _ => (exp_pos _).le))
  exact outer.trans ((mul_le_mul_of_nonneg_right tilt mz).trans
    ((mul_le_mul_of_nonneg_left trans (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)))

def recoverPair (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (j : ℚ×ℚ) : ℤ×ℤ :=
  (⌊j.1*(g.b:ℚ)^(n+1)⌋,⌊j.2*(g.B:ℚ)^(n+1)⌋)

theorem recoverPairTarget (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (v w : ℕ×ℕ)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (c : Fin (n+2)→ℤ) :
    recoverPair g n (BinaryCoefficientLaw.target g c)=pairTarget n v w c := by
  rw [←pairTargetRational g n v w av bv aw bw]
  have bn : (g.b:ℚ)^(n+1)≠0 := pow_ne_zero _ (Int.cast_ne_zero.mpr g.hb)
  have bN : (g.B:ℚ)^(n+1)≠0 := pow_ne_zero _ (Int.cast_ne_zero.mpr g.hB)
  simp only [recoverPair,div_mul_cancel₀ _ bn,div_mul_cancel₀ _ bN,Int.floor_intCast,Prod.eta]

theorem pairConditionalOnPlane (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (v w : ℕ×ℕ)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (ρ : CoefficientPhaseLattice.Root g n) (R U : Root) (z : ℕ) (σ : ℝ)
    (root : ∀c : Fin (n+2)→ℤ,
      BinaryCoefficientLaw.target g c∈CoefficientPhaseLattice.allowed g n ρ ↔
        (pairTarget n v w c).1∈R.allowed) :
    conditioned (CoefficientLaw.raw σ) (pairTarget n v w) (pairAllowed R) (pairCofactorTest R U z)=
      conditioned (CoefficientLaw.raw σ) (BinaryCoefficientLaw.target (n:=n) g)
        (CoefficientPhaseLattice.allowed g n ρ) (fun j => pairCofactorTest R U z (recoverPair g n j)) := by
  let T := CoefficientPhaseLattice.allowed g n ρ
  let t := BinaryCoefficientLaw.target (n:=n) g
  let W := pairAllowed R
  let p := pairTarget n v w
  let a := pairCofactorTest R U z
  have hit (c) : t c∈T ↔ p c∈W := root c
  have mask (c : Fin (n+2)→ℤ) (G : ℤ×ℤ→ℝ) :
      W.indicator G (p c)=T.indicator (fun j => G (recoverPair g n j)) (t c) := by
    by_cases h : p c∈W
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((hit c).mpr h)]
      exact congrArg G (recoverPairTarget g n v w av bv aw bw c).symm
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt (hit c).mp h)]
  unfold conditioned
  change (∑'c, CoefficientLaw.raw σ c*W.indicator a (p c))/(∑'c,CoefficientLaw.raw σ c*W.indicator (fun _ => 1) (p c))=
    (∑'c,CoefficientLaw.raw σ c*T.indicator (fun j => a (recoverPair g n j)) (t c))/
      (∑'c,CoefficientLaw.raw σ c*T.indicator (fun _ => 1) (t c))
  simp_rw [mask]

/-- The remaining off-diagonal analytic inequality concerns the
positive conditional cofactor test on the physical plane. The
original ideal coefficient expectation pays its actual root mass. -/
theorem idealOffDiagonalFromPlane {n q y z M V P Q r : ℕ} [Fact q.Prime] {σ : ℝ} (sp : 1≤σ)
    (f : Fin ((n+2)+1)→ℤ) (q2 : 2<q) (qv : q≤V/2)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    {v w : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s)
    (g : BinaryCoefficientLaw.Geometry) (ρ : CoefficientPhaseLattice.Root g n)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (S1 : 1≤scalarWidth n v σ) (fine : scalarError v σ<1)
    (flat : thetaError (scalarWidth n v σ/(q:ℝ))≤1/2)
    (tilt : (1+scalarError v σ)^(n+1)/(1-scalarError v σ)^(n+1)≤2) (K : ℝ) (Kz : 0≤K) :
    let R := sourceRoot f q2 qv hq hr s hs hv
    let U := sourceRoot f q2 qv hq hr s hs hw
    (∀c : Fin (n+2)→ℤ,BinaryCoefficientLaw.target g c∈CoefficientPhaseLattice.allowed g n ρ ↔
      (pairTarget n v w c).1∈R.allowed) →
    conditioned (CoefficientLaw.raw σ) (BinaryCoefficientLaw.target (n:=n) g)
      (CoefficientPhaseLattice.allowed g n ρ)
      (fun j => pairCofactorTest R U z (recoverPair g n j))≤K →
    SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2)
      (fun xs => sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs)≤12*K/q := by
  intro R U root conditional
  let t := ScalarCoefficientPlane.target n v.1 v.2
  let B := mean (CoefficientLaw.mass (CoefficientLaw.raw σ) t) (R.allowed.indicator (fun _ => 1))
  have factor := pairRootFactor (z:=z) sp f q2 qv hq hr s hs hv hw
  change SamplerTransfer.vector (SamplerTransfer.ideal σ) (n+2)
      (fun xs => sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs)=
    B*conditioned (CoefficientLaw.raw σ) (pairTarget n v w) (pairAllowed R) (pairCofactorTest R U z) at factor
  have physical := pairConditionalOnPlane g n v w av bv aw bw ρ R U z σ root
  rw [physical] at factor
  obtain ⟨_,bp,prim,_,_,_⟩ := sourcePointGeometry s hq hr hv
  have rootUpper := idealRootMassBound (n:=n) v ((Nat.zero_le _).trans_lt bp) prim R sp S1 fine flat tilt
  change B≤12/(q:ℝ) at rootUpper
  have nz (j : ℤ) : 0≤CoefficientLaw.mass (CoefficientLaw.raw σ) t j :=
    tsum_nonneg (fun _ => (exp_pos _).le)
  have iz (j : ℤ) : 0≤R.allowed.indicator (fun _ => (1:ℝ)) j := by
    by_cases h : j∈R.allowed <;> simp [Set.indicator,h]
  have Bz : 0≤B := div_nonneg (tsum_nonneg (fun j => mul_nonneg (nz j) (iz j))) (tsum_nonneg nz)
  rw [factor]
  exact ((mul_le_mul_of_nonneg_left conditional Bz).trans
    (mul_le_mul_of_nonneg_right rootUpper Kz)).trans_eq (by
      change 12/(q:ℝ)*K=12*K/q
      ring)

end FifthSourceIdealPair

#print axioms FifthSourceIdealPair.multiplierUnit
#print axioms FifthSourceIdealPair.listedObservation
#print axioms FifthSourceIdealPair.pointTestAtEvaluation
#print axioms FifthSourceIdealPair.idealPushforward
#print axioms FifthSourceIdealPair.idealDiagonalWindow
#print axioms FifthSourceIdealPair.coreFromGRH
#print axioms FifthSourceIdealPair.idealDiagonalFromGRH
#print axioms FifthSourceIdealPair.diagonalPrice
#print axioms FifthSourceIdealPair.sourceBaseUnit
#print axioms FifthSourceIdealPair.fifthDiagonalAtScales
#print axioms FifthSourceIdealPair.pairTargetRational
#print axioms FifthSourceIdealPair.affineResidue
#print axioms FifthSourceIdealPair.idealPairPushforward
#print axioms FifthSourceIdealPair.actualPairGeometry
#print axioms FifthSourceIdealPair.actualPairCoset
#print axioms FifthSourceIdealPair.pairRootFactor
#print axioms FifthSourceIdealPair.idealRootMassBound
#print axioms FifthSourceIdealPair.pairConditionalOnPlane
#print axioms FifthSourceIdealPair.idealOffDiagonalFromPlane
