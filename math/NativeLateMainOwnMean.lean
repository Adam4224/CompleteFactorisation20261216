module

public import NativeLateMainFixedSite
public import NativeLateMainFixedCount
public import NativeLateMainLowerScalar
public import NativeLateMainUnmarkedGuard
public import PhysicalLateMainAssembly

@[expose] public section

/-! Astra 6.2. The fixed-tag q=1 scalar floor on the original full
Option word, retaining the exhaustion branch and the actual setup test. -/
noncomputable section
namespace NativeLateMainOwnMean
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Tagged)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (timeTop)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards sigma)
open NativeLateMainGeometry (sourceExponent childExponent)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (ordinary potential observed atPoint densitySum)
open NativeLateMainRootTape (sigmaPos)
open FifthIncomingPublic (BaseFamily)
open PhysicalAcceptedMoments (accept)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open MainPrivateGenusLimit (Rough)
open OriginalMainCalibration (Mode)
open PhysicalPointTest (test ref)
open OriginalFieldLaw FiniteExpectation
open OriginalFiniteCoefficientLaw (vectors)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 8500000
set_option maxRecDepth 22000
set_option linter.hashCommand false

def coefficients (k N n : ℕ) (large : 64≤N.size) : Law (List (Option ℤ)) :=
  vectors (sigma k N) N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) (n+2)

def siteRead {n : ℕ} (k N : ℕ) (i : Fin 5) (Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (xs : List (Option ℤ)) : ℝ :=
  DyadicSearchLaw.completed
    (fun x=>ScalarPopulations.ordinary (childCeiling k N i) (FifthOwnFieldCount.fieldValue n Q r f v x)) xs

theorem wordRange {k N n : ℕ} [NeZero N] (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    0≤observed (N:=N) k i p Q r f xs ∧
    observed (N:=N) k i p Q r f xs≤((rationalPoints k N i p Q r).card:ℝ) := by
  unfold observed
  split
  · unfold potential ordinary
    split
    · exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card (filter_subset _ _))⟩
    · rw [card_empty,Nat.cast_zero]
      exact ⟨le_rfl,Nat.cast_nonneg _⟩
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩

theorem wordSum {k N n : ℕ} [NeZero N] (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (qu : IsUnit (Q:ZMod N)) (xs : List (Option ℤ)) :
    observed (N:=N) k i p Q r f xs=
      ∑v∈rationalPoints k N i p Q r,siteRead k N i Q r f v xs := by
  rw [observed,if_pos qu]
  unfold potential ordinary siteRead DyadicSearchLaw.completed
  by_cases done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · simp only [if_pos done,ScalarPopulations.ordinary,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  · simp only [if_neg done,card_empty,Nat.cast_zero,sum_const_zero]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Rough N → ∀(i : Fin 5) (p n : ℕ),Tagged N i p → n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀base : BaseFamily N n (M N) B₂,∀(large : 64≤N.size) (Q r : ℕ),
      Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
      let f := base.form Q r
      let P := coefficients k N n large
      let Z := observed (N:=N) k i p Q r f
      let C := ((rationalPoints k N i p Q r).card:ℝ)
      (∀v∈rationalPoints k N i p Q r,exp (-H N)≤atPoint k N i Q r v ∧
        lowerConstant*atPoint k N i Q r v≤P.mean (siteRead k N i Q r f v)) ∧
      lowerConstant*densitySum k N i p Q r≤P.mean Z ∧ lowerConstant*exp (-H N)*C≤P.mean Z := by
  have lower := (eventually_all_finset (univ : Finset (Fin 5))).mpr
    (fun i _=>NativeLateMainLowerScalar.actual rh grh late i 1 zero_lt_one)
  filter_upwards [lower,actualGuards late,PhysicalLateMainAssembly.tagRange late,timeTop.eventually_ge_atTop 0]
    with N point guards windows H0
  intro nz rough i p n tag deg B₂ irr mon bd base large Q r hQ hr qu f P Z C
  obtain ⟨pp,s,band,tag⟩ := tag
  let g := guards i s band
  let S := rationalPoints k N i p Q r
  let o : Mode (sourceExponent k N i) (childExponent k N i) 1 zero_lt_one := .ordinary
  have cut : 1≤childCeiling k N i := Nat.pow_pos (by decide)
  have good : ∀l : ℕ,l.Prime → l≤2*lowEdge s → ¬l∣N :=
    fun l lp le=>rough l lp (le.trans (windows i s band))
  have floor (v : ℕ×ℕ) (hv : v∈S) : exp (-H N)≤atPoint k N i Q r v ∧
      lowerConstant*atPoint k N i Q r v≤P.mean (siteRead k N i Q r f v) := by
    have data := @NativeLateMainFixedSite.pointData k N p Q r s i g pp tag hQ hr v hv
    have h := point i (mem_univ _) n 1 (2*lowEdge s) Q r deg (Or.inl rfl) cut good hQ hr B₂ mon irr bd base
      o 0 (Or.inl rfl) v data
    have ep : exp (-H N)≤exp (-(966/1000:ℝ)*H N) := exp_le_exp.mpr (by linarith only [H0])
    refine ⟨ep.trans h.1,?_⟩
    change _≤(vectors (sigma k N) N.size (sigmaPos k large)
      ((by decide : 0<64).trans_le large) (n+2)).mean _
    rw [OriginalFiniteCoefficientLaw.original]
    change _ ≤ DyadicCoefficientDraw.tape (sigma k N) N.size (n+2)
      (DyadicSearchLaw.completed (fun x => ScalarPopulations.ordinary (childCeiling k N i)
        (FifthOwnFieldCount.fieldValue n Q r f v x)))
    simpa only [f,childCeiling,childExponent,atPoint,NativeLateMainProxyMoment.density,o,Mode.ask,PhysicalLateMainLaw.finite,eq_self,if_true,
      test,PhysicalSignedPhase.Test.read,FifthChildPointCase.value,Nat.cast_one,Int.ediv_one,FifthOwnFieldCount.fieldValue]
      using h.2
  have sum : lowerConstant*densitySum k N i p Q r≤P.mean Z := by
    change lowerConstant*(∑v∈S,atPoint k N i Q r v)≤P.mean Z
    rw [mul_sum]
    have e := sum_le_sum (s:=S) (fun v hv=>(floor v hv).2)
    have eZ : Z=fun xs=>∑v∈S,siteRead k N i Q r f v xs := by
      funext xs
      exact wordSum i p Q r f qu xs
    rw [eZ,P.mean_sum]
    exact e
  have cardinal : lowerConstant*exp (-H N)*C≤lowerConstant*densitySum k N i p Q r := by
    have q := sum_le_sum (s:=S) (fun v hv=>(floor v hv).1)
    simp only [sum_const,nsmul_eq_mul] at q
    exact (by ring : lowerConstant*exp (-H N)*C=lowerConstant*(C*exp (-H N))).le.trans
      (mul_le_mul_of_nonneg_left q lowerConstant_pos.le)
  exact ⟨floor,sum,cardinal.trans sum⟩

def drift (N : ℕ) : ℝ := (4/lowerConstant)*exp (-H N)

theorem driftSmall : ∀ᶠ N : ℕ in atTop,2*exp (-(2*H N))≤1/2 ∧ drift N≤1/9 := by
  filter_upwards [timeTop.eventually_ge_atTop (max 4 (log (36/lowerConstant)))] with N h
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  have p : 4≤exp (2*H N) := by linarith only [h1,add_one_le_exp (2*H N)]
  have q : 36/lowerConstant≤exp (H N) :=
    (exp_log (div_pos (by norm_num) lowerConstant_pos)).symm.le.trans (exp_le_exp.mpr h2)
  refine ⟨?_,?_⟩
  · rw [exp_neg,←div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [p])
  · rw [drift,exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤1/9)
    convert h using 1
    ring

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(i : Fin 5) (p n : ℕ),Tagged N i p → n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀base : BaseFamily N n (M N) B₂,∀(large : 64≤N.size) (Q r : ℕ),
      Q∈fieldPrimes (M N) → r∈offsets (M N) → IsUnit (Q:ZMod N) →
      let f := base.form Q r
      let P := coefficients k N n large
      let A := accept (N:=N) Q r f
      let Z := observed (N:=N) k i p Q r f
      let C := ((rationalPoints k N i p Q r).card:ℝ)
      let μ := P.mean Z
      let ν := (conditioned P A).mean Z
      1/2≤P.prob A ∧ 0≤μ ∧ |ν-μ|≤drift N*μ ∧ (8/9:ℝ)*μ≤ν ∧
      (μ=0 ↔ C=0) ∧ (ν=0 ↔ C=0) := by
  filter_upwards [original rh grh late,NativeLateMainUnmarkedGuard.fibre late 2 (by norm_num),driftSmall]
    with N floors guards shrunk
  intro nz odd rough i p n tag deg B₂ irr mon bd base large Q r hQ hr qu f P A Z C μ ν
  have lower : lowerConstant*exp (-H N)*C≤μ :=
    (floors rough i p n tag deg irr mon bd base large Q r hQ hr qu).2.2
  have loss : 1-P.prob A≤2*exp (-(2*H N)) :=
    guards odd rough deg base hQ hr qu (sigmaPos k large) ((by decide : 0<64).trans_le large)
  have ap : (1:ℝ)/2≤P.prob A := by linarith only [loss,shrunk.1]
  have word (xs) : 0≤Z xs ∧ Z xs≤C := wordRange i p Q r f xs
  have μ0 : 0≤μ := P.mean_nonneg (fun x _=>(word x).1)
  have μU : μ≤C := (P.mono (g:=fun _=>C) (fun x _=>(word x).2)).trans_eq (P.mean_const _)
  have ν0 : 0≤ν := (conditioned P A).mean_nonneg (fun x _=>(word x).1)
  have νU : ν≤C := ((conditioned P A).mono (g:=fun _=>C) (fun x _=>(word x).2)).trans_eq ((conditioned P A).mean_const _)
  have delta := (AcceptedCountTransfer.shift P A Z (fun x _=>(word x).1) (fun x _=>(word x).2)).trans
    (mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg _))
  have half := mul_le_mul_of_nonneg_right ap (abs_nonneg (ν-μ))
  have delta' : |ν-μ|≤4*exp (-(2*H N))*C := by linarith only [delta,half]
  have d0 : 0≤drift N := mul_nonneg (div_nonneg (by norm_num) lowerConstant_pos.le) (exp_pos _).le
  have rel : |ν-μ|≤drift N*μ := delta'.trans (calc
    _ = drift N*((lowerConstant*exp (-H N))*C) := by
      unfold drift
      rw [show -(2*H N)=-H N+ -H N by ring,exp_add]
      field_simp [lowerConstant_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left lower d0)
  have νL : (8/9:ℝ)*μ≤ν := by
    have p := (abs_le.mp rel).1
    have h := mul_le_mul_of_nonneg_right shrunk.2 μ0
    linarith only [p,h]
  have inverse (h : lowerConstant*exp (-H N)*C≤0) : C=0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h (mul_pos lowerConstant_pos (exp_pos _))) (Nat.cast_nonneg _)
  have zeroμ : μ=0 ↔ C=0 := ⟨fun h=>inverse (h ▸ lower),fun h=>le_antisymm (h ▸ μU) μ0⟩
  refine ⟨ap,μ0,rel,νL,zeroμ,?_⟩
  exact ⟨fun z=>zeroμ.mp (le_antisymm (nonpos_of_mul_nonpos_right (z ▸ νL) (by norm_num)) μ0),
    fun h=>le_antisymm (h ▸ νU) ν0⟩

end NativeLateMainOwnMean
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnMean.original
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnMean.accepted
