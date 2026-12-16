module

public import LateMainSourceGateCost
public import LateMainSourceFloor
import all LateInternalQuotaCost

@[expose] public section

/-! Astra 6.2. Native top source counters with the literal scanner
prices, including the child subtree cost for every reached candidate.
The polynomial coefficient charges arithmetic and tape bookkeeping. -/

noncomputable section
namespace LateMainSourceWork
open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open FifthIncomingNormalization (y)
open FifthHighBoxes (E)
open NativeLateMainSchedule (childCeiling)
open LateInternalGeometry (lower)
open LateMainSourceSearch (Address)
open FifthPrintedStoppedSource (rawFromInverse rawInverse algebraicInverse)
open FifthRecursiveSourceTransaction (Result search)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RoutedSourceTransaction (algebraicCap candidateCap)
open AuxiliaryExecutedCounters (Calls charge counted)
open LateInternalGatePrices (genus elliptic)
open LateInternalCounterQuotas (reserveQ)
open LateInternalChargedWork (poly)
open private small timeRate quota from LateInternalQuotaCost
open scoped Classical Topology
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

theorem inverseCaps {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,
      (rawInverse (LatePrivateCutoffs.zetaQ k) N:ℝ)≤exp ((341/1000:ℝ)*H N) ∧
      (algebraicInverse (LatePrivateCutoffs.zetaQ k) N:ℝ)≤exp ((338/1000:ℝ)*H N) := by
  obtain ⟨hr,_,ha,_⟩ := small k late
  filter_upwards [timeRate.eventually (gt_mem_nhds (by norm_num : (83/100:ℝ)<8301/10000)),
    timeTop.eventually_ge_atTop (10000*log 2),timeTop.eventually_gt_atTop 0] with N scale rnd hp
  have fit := ((div_lt_iff₀ hp).mp scale).le
  have round : log 2≤H N/10000 := by linarith only [rnd]
  have reach {a b : ℚ} (ap : 0≤a) (ab : a≤b) {u : ℝ}
      (small : ((b:ℝ)*(8301/10000)+1/10000)≤u) :
      (MainInternalCleanQuotas.quota N a:ℝ)≤exp (u*H N) :=
    (quota ap ab hp.le fit round).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right small hp.le))
  have algEq : algebraicInverse (LatePrivateCutoffs.zetaQ k) N=
      MainInternalCleanQuotas.quota N (LateInternalCounterQuotas.algHi k) := by
    unfold algebraicInverse MainInternalCleanQuotas.quota
    norm_num [FifthPrintedRawQuota.theta,LateInternalCounterQuotas.algHi,LatePrivateCutoffs.zetaQ,reserveQ]
  rw [algEq]
  exact ⟨reach hr.1 hr.2 (by norm_num),reach ha.1 ha.2 (by norm_num)⟩

def metered (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (bits : Address k N i p Q r C) : Calls×(Unit×Outcome N Word) :=
  let z:=LatePrivateCutoffs.zetaQ k
  counted (fun _=>LateMainSourceFloor.trial k N i n p Q r f xs fieldBad descend)
    (MainInternalFreshTape.toList (rawFromInverse (LateMainSourceSearch.rawTapeInverse k N) N) bits)
    (algebraicCap N (algebraicInverse z N)) (candidateCap N) ()

private theorem erase {N : ℕ} {C : Type} (T : Unit→C→Result N Unit) :
    ∀xs a c h,(counted T xs a c h).2=search T xs a c h := by
  intro xs
  induction xs with
  | nil => intros;rfl
  | cons x xs ih =>
    intro a c h
    cases a with
    | zero => rfl
    | succ a =>
      cases c with
      | zero => rfl
      | succ c =>
        simp only [counted,search,charge]
        split
        · exact ih _ _ _
        · rfl

theorem meteredExact (k N : ℕ) (i : Fin 5) (n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (fieldBad : ℤ) {C : Type} (descend : ∀q : ℕ,ZMod q→C→Outcome N Word)
    (bits : Address k N i p Q r C) :
    let u:=metered k N i n p Q r f xs fieldBad descend bits
    let z:=LatePrivateCutoffs.zetaQ k
    u.2.2=LateMainSourceFloor.run k N i n p Q r f xs fieldBad descend bits ∧
    u.1.raw≤rawFromInverse (rawInverse z N) N ∧
    u.1.algebraic≤algebraicCap N (algebraicInverse z N) ∧ u.1.candidates≤candidateCap N := by
  intro u z
  constructor
  · exact congrArg Prod.snd (erase _ _ _ _ ())
  · have h := AuxiliaryExecutedCounters.within (fun _=>LateMainSourceFloor.trial k N i n p Q r f xs fieldBad descend)
      (MainInternalFreshTape.toList (rawFromInverse (LateMainSourceSearch.rawTapeInverse k N) N) bits)
      (algebraicCap N (algebraicInverse z N)) (candidateCap N) ()
    rw [MainInternalFreshTape.toListLength] at h
    exact ⟨h.1.trans_eq (congrArg (fun b => rawFromInverse b N) (LateMainSourceSearch.rawTapeInverse_eq k N)), h.2⟩

def chargeAmount (k N C d : ℕ) (i : Fin 5) (u : Calls) : ℝ :=
  (poly N C d:ℝ)*((u.raw:ℝ)*genus (y N)+(u.algebraic:ℝ)*
    (genus (2^lower k N)+elliptic (childCeiling k N i))+(u.candidates:ℝ))+
    ((u.candidates:ℝ)*(N.size+1))*exp ((958/1000:ℝ)*H N)

private theorem capUpper (k N : ℕ) :
    let z:=LatePrivateCutoffs.zetaQ k
    let P:=4194304*(N.size+1)
    rawFromInverse (rawInverse z N) N≤P*rawInverse z N ∧
    algebraicCap N (algebraicInverse z N)≤P*algebraicInverse z N ∧
    candidateCap N≤P := by
  intro z P
  have rep : FifthPrintedRawQuota.repeats N≤7*(N.size+1) :=
    (AuxiliaryPrintedWork.repeatsUpper N).trans (by omega)
  refine ⟨?_,?_,?_⟩
  · unfold rawFromInverse
    exact Nat.mul_le_mul_right _ (by dsimp only [P];omega)
  · unfold algebraicCap
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by dsimp only [P];omega)
  · dsimp only [candidateCap,P]
    omega

theorem charged {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (u : Calls),
    u.raw≤rawFromInverse (rawInverse (LatePrivateCutoffs.zetaQ k) N) N →
    u.algebraic≤algebraicCap N (algebraicInverse (LatePrivateCutoffs.zetaQ k) N) →
    u.candidates≤candidateCap N →
    chargeAmount k N C d i u≤exp ((960/1000:ℝ)*H N) := by
  let B : ℝ := 5*4194304*((C:ℝ)+1)
  have b0 : 0<B := by dsimp only [B]; positivity
  filter_upwards [inverseCaps late,LateInternalGatePrices.actual late,LateMainSourceGateCost.scanner late,
    LateInternalOverhead.polynomial (2/1000) B (by norm_num) b0 (d+2),timeTop.eventually_gt_atTop 0]
    with N inv genusPrice ell overhead hp
  intro i u raw alg cand
  let X : ℝ := exp ((958/1000:ℝ)*H N)
  let A : ℝ := 4194304*((N.size:ℝ)+1)
  have A0 : 0≤A := by dsimp only [A]; positivity
  obtain ⟨ru,au,cu⟩ := capUpper k N
  have aR : (u.raw:ℝ)≤A*(rawInverse (LatePrivateCutoffs.zetaQ k) N:ℝ) := by
    dsimp only [A];exact_mod_cast raw.trans ru
  have aA : (u.algebraic:ℝ)≤A*(algebraicInverse (LatePrivateCutoffs.zetaQ k) N:ℝ) := by
    dsimp only [A];exact_mod_cast alg.trans au
  have aC : (u.candidates:ℝ)≤A := by
    dsimp only [A];exact_mod_cast cand.trans cu
  have rCap := aR.trans (mul_le_mul_of_nonneg_left inv.1 A0)
  have aCap := aA.trans (mul_le_mul_of_nonneg_left inv.2 A0)
  have calcBound {x z a b : ℝ} (hx : x≤A*exp (a*H N)) (hz : z≤exp (b*H N))
      (z0 : 0≤z) (fit : a+b≤958/1000) : x*z≤A*X := by
    calc
      _ ≤ (A*exp (a*H N))*exp (b*H N) := mul_le_mul hx hz z0 (mul_nonneg A0 (exp_pos _).le)
      _ = A*exp ((a+b)*H N) := by rw [mul_assoc,←exp_add,add_mul]
      _ ≤ A*X := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right fit hp.le)) A0
  have r := calcBound rCap genusPrice.1 (Nat.cast_nonneg _) (by norm_num)
  have a1 := calcBound aCap genusPrice.2.1 (Nat.cast_nonneg _) (by norm_num)
  have a2 := calcBound aCap (ell i) (Nat.cast_nonneg _) (by norm_num)
  have X1 : 1≤X := one_le_exp (by positivity)
  have c1 : (u.candidates:ℝ)≤A*X := aC.trans (le_mul_of_one_le_right A0 X1)
  have n0 : 0≤(N.size:ℝ)+1 := by positivity
  have child : ((u.candidates:ℝ)*((N.size:ℝ)+1))*X≤(A*((N.size:ℝ)+1))*X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aC n0) (exp_pos _).le
  have local' : (u.raw:ℝ)*genus (y N)+(u.algebraic:ℝ)*
      ((genus (2^lower k N):ℝ)+elliptic (childCeiling k N i))+(u.candidates:ℝ)≤4*(A*X) := by
    rw [mul_add]
    linarith only [r,a1,a2,c1]
  unfold chargeAmount
  push_cast
  have localPay := mul_le_mul_of_nonneg_left local' (Nat.cast_nonneg (poly N C d))
  have joined : (poly N C d:ℝ)*((u.raw:ℝ)*genus (y N)+(u.algebraic:ℝ)*
      ((genus (2^lower k N):ℝ)+elliptic (childCeiling k N i))+(u.candidates:ℝ))+
      ((u.candidates:ℝ)*((N.size:ℝ)+1))*X≤(4*(poly N C d:ℝ)*A+A*((N.size:ℝ)+1))*X := by
    calc
      _ ≤ (poly N C d:ℝ)*(4*(A*X))+(A*((N.size:ℝ)+1))*X := add_le_add localPay child
      _ = _ := by ring
  refine joined.trans ?_
  have n1 : 1≤(N.size:ℝ)+1 := by linarith only [(Nat.cast_nonneg N.size : (0:ℝ)≤(N.size:ℝ))]
  have powTwo : ((N.size:ℝ)+1)^(d+1)≤((N.size:ℝ)+1)^(d+2) :=
    pow_le_pow_right₀ n1 (by omega)
  have coeff : 4*(poly N C d:ℝ)*A+A*((N.size:ℝ)+1)≤B*((N.size:ℝ)+1)^(d+2) := by
    dsimp only [poly,A,B]
    push_cast
    have first := mul_le_mul_of_nonneg_left powTwo (by positivity : (0:ℝ)≤4*4194304*C)
    have third : 0≤((C:ℝ)+1)*((N.size:ℝ)+1)^(d+2) := by positivity
    have liftPower : ((N.size:ℝ)+1)^2≤((N.size:ℝ)+1)^(d+2) :=
      pow_le_pow_right₀ n1 (by omega)
    have extra := mul_le_mul_of_nonneg_left liftPower (by norm_num : (0:ℝ)≤4194304)
    rw [pow_succ _ d] at first
    nlinarith only [first,extra,third]
  calc
    _ ≤ exp ((2/1000:ℝ)*H N)*X := mul_le_mul_of_nonneg_right (coeff.trans overhead) (exp_pos _).le
    _ = _ := by dsimp only [X];rw [←exp_add];congr 1;ring

end LateMainSourceWork
set_option linter.hashCommand false in
#print axioms LateMainSourceWork.meteredExact
set_option linter.hashCommand false in
#print axioms LateMainSourceWork.charged
