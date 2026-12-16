module

public import LateInternalResidual
public import LateInternalProxyAverage
public import PhysicalLateAuxiliaryErrors

@[expose] public section

/-! Astra 6.2. The concrete varying main coefficient count approximates
the sum of its physical site densities in the original finite root law. -/
noncomputable section
namespace LateInternalCountError

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (BaseFamily)
open PhysicalPointTest (Request test)
open OriginalMainProxyConcentration (error)
open LateInternalReferenceBudget (scale K Kp)
open LateInternalProxyAverage (siteSum proxySum)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 13000000
set_option maxRecDepth 23000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def hits {q n : ℕ} (k N e : ℕ) (o : Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (c : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈childBox q (y N) (M N) (width k N e) Q r s,
    (test o).read (FifthChildPointCase.value q Q r f v c)

def potential {q n : ℕ} (k N e : ℕ) (o : Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  if none∈xs then 0 else hits k N e o f Q r s (PhysicalFiniteSampler.decode (n+2) xs)

def observed {q n : ℕ} (k N e : ℕ) (o : Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  if IsUnit (Q:ZMod N) then potential k N e o f Q r s xs else 0

private theorem parts {q n : ℕ} (k N e : ℕ) (o : Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod q) (c : Fin (n+2)→ℤ) :
    hits k N e o f Q r s c =
      (∑v∈childBox q (y N) (M N) (width k N e) Q r s,
        LateInternalConditional.residualValue (q:=q) (Q:=Q) (r:=r) k N e o f v c)+
      proxySum k N e o f Q r s c := by
  unfold hits proxySum LateInternalProxyMoment.proxy OriginalMainProxyRadial.read
    LateInternalConditional.residualValue
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun _ _=>by ring)

def rate (N : ℕ) : ℝ :=
  2*((54+3*MainRoutedEarlyResidual.closePrice)*(D N)^(-7*B N)+66*(error N)^2)*(2*K^2)^2

theorem decay : Tendsto rate atTop (𝓝 0) := by
  obtain ⟨err,res,_⟩ := PhysicalLateAuxiliaryErrors.decay 15
  let C := 54+3*MainRoutedEarlyResidual.closePrice
  have a := (tendsto_const_nhds (x:=C)).mul res
  have b := (tendsto_const_nhds (x:=(66:ℝ))).mul err
  have z := ((tendsto_const_nhds (x:=(2:ℝ))).mul (a.add b)).mul
    (tendsto_const_nhds (x:=(2*K^2)^2))
  simpa only [C,mul_zero,zero_add,zero_mul,rate] using! z

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,(∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let e := e₀ N
      let c := scale k N e q.val o.ask
      let f := A.form
      let ν := FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) f (q:=q.val)
      0<c ∧ ν (fun Q r (s : ZMod q.val) xs=>
        (potential k N e o.ask (f Q r) Q r s xs/c-siteSum k N e o.ask Q r s/c)^2)≤rate N := by
  filter_upwards [LateInternalResidual.original late rh grh e₀ fit ω ω0,
    LateInternalProxyAverage.original late rh grh e₀ fit ω ω0,
    LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,geometry] with N signed prox refs geom
  intro n dn q qhi o rough B₂ irr mon bd A large e c f ν
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let V := width k N e
  let m := childReference q.val (y N) (M N) V
  let b := LateInternalReferenceBudget.ceiling k N e q.val o.ask
  let Z := fun Q r (s : ZMod q.val) xs=>
    hits k N e o.ask (f Q r) Q r s (PhysicalFiniteSampler.decode (n+2) xs)-siteSum k N e o.ask Q r s
  let U := fun Q r (s : ZMod q.val) xs=>
    proxySum k N e o.ask (f Q r) Q r s (PhysicalFiniteSampler.decode (n+2) xs)-siteSum k N e o.ask Q r s
  let R := fun Q r (s : ZMod q.val) xs=>
    ∑v∈childBox q.val (y N) (M N) V Q r s,
      LateInternalConditional.residualValue (q:=q.val) (Q:=Q) (r:=r) k N e o.ask (f Q r) v
        (PhysicalFiniteSampler.decode (n+2) xs)
  have law : ∀Q r (s : ZMod q.val) xs,Z Q r s xs=R Q r s xs+U Q r s xs := by
    intro Q r s xs
    simp only [Z,U,R,V,parts]
    ring
  have bound:=MainGlobalCountMoment.assemble (M:=M N) (NativeLateMainRootTape.originalSampler k N large) f Z R U law
  have rbound:=signed n dn q qhi o rough irr mon bd A large
  have ubound:=prox n dn q qhi o A large
  let multiplier := 2*((54+3*MainRoutedEarlyResidual.closePrice)*(D N)^(-7*B N)+66*(error N)^2)
  have positive := refs q.val o (incomingData q).1 (incomingData q).2.1.le qhi
  have p : 0<c := positive.2.1
  have total : ν (fun Q r s xs=>(Z Q r s xs)^2)≤multiplier*(m*b)^2 :=
    bound.trans ((mul_le_mul_of_nonneg_left (add_le_add rbound ubound) (by norm_num)).trans_eq (by dsimp only [multiplier];ring))
  refine ⟨p,?_⟩
  have guard :=
    FifthIncomingPublic.orderedOnMarks (NativeLateMainRootTape.originalSampler k N large) (M N) f
      (fun Q r (s : ZMod q.val) xs=>
        (potential k N e o.ask (f Q r) Q r s xs/c-siteSum k N e o.ask Q r s/c)^2)
      (fun Q r (s : ZMod q.val) xs=>(1/c^2)*(Z Q r s xs)^2) (fun Q _ r _ s xs mark=>by
        simp only [potential,if_neg mark.2.1,Z]
        rw [←sub_div,div_pow,div_eq_inv_mul,one_div])
  rw [FifthIncomingPublic.scaleOnMarks] at guard
  have c0 : 0≤1/c^2 := one_div_nonneg.mpr (sq_nonneg _)
  have coefficientPos : 0≤multiplier := by
    have a := mul_nonneg (show 0≤54+3*MainRoutedEarlyResidual.closePrice by norm_num [MainRoutedEarlyResidual.closePrice])
        (rpow_nonneg (zero_le_one.trans geom.1) (-7*B N))
    exact mul_nonneg (by norm_num) (add_nonneg a (mul_nonneg (by norm_num) (sq_nonneg _)))
  have tend : (m*b)^2≤((2*K^2)*c)^2 :=
    pow_le_pow_left₀ ((exp_pos _).le.trans positive.2.2.1) positive.2.2.2.1 _
  calc
    _ ≤ (1/c^2)*ν (fun Q r s xs=>(Z Q r s xs)^2) := guard
    _ ≤ (1/c^2)*(multiplier*(m*b)^2) := mul_le_mul_of_nonneg_left total c0
    _ ≤ (1/c^2)*(multiplier*((2*K^2)*c)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tend coefficientPos) c0
    _ = rate N := by unfold rate; change _=multiplier*(2*K^2)^2; field_simp [p.ne'] <;> ring

end LateInternalCountError
#print axioms LateInternalCountError.original
#print axioms LateInternalCountError.decay
