module

public import PhysicalLateMainGrid
public import NativeLateMainProjection
public import PhysicalRationalNonunit

@[expose] public section

/-! Astra 6.2. A rare-fibre debit for a complete pooled late main source
band, on the actual prospective and marked rational populations. -/
noncomputable section
namespace NativeLateMainDeficiency

open Filter Real Finset IntegerInputScales FifthIncoming
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (mesh meshRanges primeMargins workScale workTop)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainRootTape (originalSampler)
open FifthIncomingPublic (markedMean BaseFamily)
open PhysicalAcceptedMoments (accept)
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 9200000
set_option maxRecDepth 18000
set_option linter.hashCommand false

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def scarcity (q y M V P Q r : ℕ) (t : ZMod q) : Prop :=
  (sourceCount q y M V P Q r t:ℝ)<sourceReference q y M V P/2

def price (q y M V P : ℕ) : ℝ :=
  67584*log (M:ℝ)*(productEnd M V).size/sourceReference q y M V P

private theorem uniformLow {q y M V P Q : ℕ} [Fact q.Prime] (hQ : Q∈fieldPrimes M) :
    sourceReference q y M V P≤
      OriginalSmoothRationalGrid.reference Q q (pooledNumerators q y M V P) (childDenominators V) := by
  have qpr := (Fact.out : q.Prime)
  obtain ⟨pQ,_,QM⟩ := fieldPrimeData hQ
  have pos : 0<(q.totient:ℝ)*(Q.totient:ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr qpr.pos)) (Nat.cast_pos.mpr (Nat.totient_pos.mpr pQ.pos))
  have den : (q.totient:ℝ)*(Q.totient:ℝ)≤(q:ℝ)*(M:ℝ) := by
    exact_mod_cast Nat.mul_le_mul (Nat.totient_le q) ((Nat.totient_le Q).trans QM)
  rw [sourceReference,OriginalSmoothRationalGrid.reference,div_div]
  exact div_le_div_of_nonneg_left (by positivity) pos den

/-- The full-box rational deficit uses the unmeshed pooled residual.
Thus its bound retains the population factor m^(-1). -/
theorem prospective {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s → ∀q : Incoming k N,
      q.val≤childCeiling k N i →
      let V := sourceWidth k N i
      let P := lowEdge s
      FifthChildRationalGrid.markedMean q.val (M N) (fun Q r t=>if scarcity q.val (y N) (M N) V P Q r t then 1 else 0)≤
        price q.val (y N) (M N) V P := by
  obtain ⟨C,C0,principal⟩ := sourcePrincipal grh
  filter_upwards [PhysicalLateMainGrid.allowanceAll late rh C0,actualGuards late,
    NativeLateMainPoolPrices.poolFloor late rh grh,NativeLateMainRootTape.originalEnv rh,primeMargins,meshRanges]
    with N allowance guards floor env primes meshR
  intro i s band q qY V P
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let m := sourceReference q.val (y N) (M N) V P
  let R := fun Q r (t : ZMod q.val)=>sourceResidualValue q.val (y N) (M N) V P Q (r,t)
  let A := fun Q r (t : ZMod q.val)=>if scarcity q.val (y N) (M N) V P Q r t then (1:ℝ) else 0
  let g := guards i s band
  have mp : 0<m := (exp_pos _).trans_le (floor i s band q qY)
  have qp := (incomingData q).1.pos
  have Mp : 0<M N := (by decide : 0<32).trans_le g.fieldLarge
  have qP := (qY.trans_lt g.childAboveTag).le
  have qV := qY.trans g.childUnderWidth
  have J : (2:ℝ)≤(mesh N:ℝ) := by exact_mod_cast meshR.1
  have j4 : (4:ℝ)≤(mesh N:ℝ)^2 := by nlinarith only [J,sq_nonneg ((mesh N:ℝ)-2)]
  have low (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (t : ZMod q.val) :
      3*m/4≤sourcePrincipalValue q.val (y N) (M N) V P Q (r,t) := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    have basic := uniformLow (q:=q.val) (y:=y N) (V:=V) (P:=P) hQ
    have h := principal Q q.val (y N) (M N) V P g.tagAboveSmooth qP qV (phaseUnit q.val (M N) Q (r,t))
    rw [←sourcePrincipalValueEq] at h
    have allow := (allowance i s band q Q hQ).trans (div_le_div_of_nonneg_left mp.le (by norm_num) j4)
    linarith only [basic,(abs_le.mp h).1,allow]
  have raw := MainRoutedPooled.pooledResidual Mp g.tagAboveSmooth qV qP g.widthPrime g.upperTag
  have f0 : 0<((3*M N/4:ℕ):ℝ) := Nat.cast_pos.mpr (by have h : 32≤M N:=g.fieldLarge;omega)
  have d0 : 0<envSize (M N)*(q.val:ℝ) := mul_pos env (Nat.cast_pos.mpr qp)
  have residual : FifthChildRationalGrid.markedMean q.val (M N) (fun Q r t=>(R Q r t)^2)≤
      MainRoutedPooledCells.paidError q.val (y N) (M N) V P := by
    rw [FifthChildRationalGrid.markedMeanSum]
    unfold MainRoutedPooledCells.paidError
    convert div_le_div_of_nonneg_right raw (mul_nonneg f0.le d0.le) using 1
    · dsimp only [R]
      field_simp [f0.ne',d0.ne',(Nat.cast_ne_zero.mpr qp.ne' : (q.val:ℝ)≠0),env.ne']
      ring
    · ring
  have paid := MainRoutedRational.finiteResidual rh (y:=y N) (q:=q.val) (P:=P) qp g.fieldLarge primes.2.1 g.widthCap
  have poly : MainRoutedPooledCells.paidError q.val (y N) (M N) V P≤
      (4224*log (M N:ℝ)*(productEnd (M N) V).size)*m := paid
  let c := 16/m^2
  have c0 : 0≤c := div_nonneg (by norm_num) (sq_nonneg m)
  have debit := FifthChildRationalGrid.markedMono q.val (M N) A (fun Q r t=>c*(R Q r t)^2) (by
    intro Q hQ r _ t _
    by_cases bad : scarcity q.val (y N) (M N) V P Q r t
    · have neg : R Q r t≤-(m/4) := by
        change (sourceCount q.val (y N) (M N) V P Q r t:ℝ)<m/2 at bad
        dsimp only [R,sourceResidualValue]
        linarith only [bad,low Q hQ r t]
      have z : m/4≤|R Q r t| := by linarith only [neg,neg_le_abs (R Q r t)]
      have zz := pow_le_pow_left₀ (div_nonneg mp.le (by norm_num : (0:ℝ)≤4)) z 2
      rw [sq_abs] at zz
      change (if scarcity q.val (y N) (M N) V P Q r t then 1 else 0)≤c*(R Q r t)^2
      rw [if_pos bad]
      have p := mul_le_mul_of_nonneg_left zz c0
      refine le_trans ?_ p
      dsimp only [c]
      field_simp [mp.ne']; norm_num
    · change (if scarcity q.val (y N) (M N) V P Q r t then 1 else 0)≤c*(R Q r t)^2
      rw [if_neg bad]
      exact mul_nonneg c0 (sq_nonneg _))
  rw [FifthChildRationalGrid.markedScale] at debit
  refine debit.trans ((mul_le_mul_of_nonneg_left (residual.trans poly) c0).trans_eq ?_)
  unfold price
  change 16/m^2*(4224*log (M N:ℝ)*(productEnd (M N) V).size*m)=67584*log (M N:ℝ)*(productEnd (M N) V).size/m
  field_simp [mp.ne']
  ring

theorem marked {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s → ∀q : Incoming k N,
      q.val≤childCeiling k N i →∀n,n+2=FifthWindowCase.mainDegree N →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let V := sourceWidth k N i
      let P := lowEdge s
      let ν := markedMean (originalSampler k N large) (M N) f (q:=q.val)
      let mass := ν (fun _ _ _ _=>1)
      1/8≤mass ∧
      ν (fun Q r t _=>if scarcity q.val (y N) (M N) V P Q r t then 1 else 0)/mass≤
        24*price q.val (y N) (M N) V P := by
  filter_upwards [prospective late rh grh,NativeLateMainMark.original late rh] with N prob mark
  intro i s hs q qb n d large f V P ν mass
  let A := fun Q r (t : ZMod q.val)=>if scarcity q.val (y N) (M N) V P Q r t then (1:ℝ) else 0
  have z0 : ∀Q r t,0≤A Q r t := fun _ _ _=>by dsimp only [A];split <;> norm_num
  obtain ⟨ml,_,proj⟩ := mark n d q large f
  have h := prob i s hs q qb
  have ep : 0≤price q.val (y N) (M N) V P :=
    ((FifthChildRationalGrid.markedMono q.val (M N) (fun _ _ _=>0) A (fun Q _ r _ t _=>z0 Q r t)).trans h)
      |> fun r=>by simpa [FifthChildRationalGrid.markedMean,originalMean] using r
  refine ⟨ml,(div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le ml)).mpr ?_⟩
  have p := (proj A (fun Q _ r _ t _=>z0 Q r t)).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤3))
  have q := mul_le_mul_of_nonneg_left ml (mul_nonneg (by norm_num : (0:ℝ)≤24) ep)
  linarith only [p,q]

end NativeLateMainDeficiency
set_option linter.hashCommand false in
#print axioms NativeLateMainDeficiency.prospective
set_option linter.hashCommand false in
#print axioms NativeLateMainDeficiency.marked
