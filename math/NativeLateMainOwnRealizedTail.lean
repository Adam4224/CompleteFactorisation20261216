module

public import NativeLateMainOwnTailAtFibre
public import NativeLateMainFixedResidualMean
public import LateAuxiliaryRates

@[expose] public section

/-! Astra 6.2. The true half-mean tail at a fixed late main tag, before
and after setup on the original unmarked field. -/
noncomputable section
namespace NativeLateMainOwnRealizedTail
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Tagged)
open FifthIncomingNormalization (M)
open NativeLateMainSchedule (sigma)
open NativeLateMainRootTape (sigmaPos)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (observed centre remainder)
open NativeLateMainOwnMean (coefficients drift)
open NativeLateMainOwnRare (rationalReference)
open FifthIncomingPublic (BaseFamily)
open PhysicalAcceptedMoments (accept)
open MainPrivateGenusLimit (Rough)
open OriginalFieldLaw FiniteExpectation
open scoped Classical BigOperators Topology
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option linter.hashCommand false

abbrev Tape := PhysicalRootedLaw.Tape

def failure {N n : ℕ} [NeZero N] (retained : Bool) (k : ℕ) (i : Fin 5) (p Q r : ℕ)
    (large : 64≤N.size) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  let P := coefficients k N n large
  let K := if retained then conditioned P (accept (N:=N) Q r f) else P
  let Z := observed (N:=N) k i p Q r f
  FiniteRealizedTail.failure (1/2) (K.mean Z) (Z xs)

def charge : ℝ := 2*(5+NativeLateMainOwnTailAtFibre.residualPrice*(16*(16+NativeLateMainFixedResidualMean.nearConstant)))

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(i : Fin 5) (p n : ℕ),
      Tagged N i p → n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N)),
    let J := NativeLateMainJointLaw.law k N (M N) (n+2) large env
    let A := NativeLateMainJointLaw.accepted (N:=N) base.form
    let K := conditioned J A
    let B₀ := fun z : Tape=>failure false k i p z.1.1 z.1.2 large (base.form z.1.1 z.1.2) z.2
    let B₁ := fun z : Tape=>failure true k i p z.1.1 z.1.2 large (base.form z.1.1 z.1.2) z.2
    J.prob B₀≤charge*(D N)^(-7*B N) ∧ K.prob B₁≤charge*(D N)^(-7*B N) := by
  filter_upwards [NativeLateMainOwnTailAtFibre.actual rh grh late,NativeLateMainOwnMean.accepted rh grh late,
    NativeLateMainOwnMean.driftSmall,NativeLateMainFixedResidualMean.original late rh grh,
    NativeLateMainOwnRare.original late rh 1 zero_lt_one,
    LateAuxiliaryRates.expPrice 1 0 1 (by norm_num) (by norm_num) zero_lt_one,geometry]
    with N localTail setup shrunk signed rareCase rarePrice geom
  intro nz odd rough i p n tag deg B₂ irr mon bd base large env J A K B₀ B₁
  let f := base.form
  let U := PhysicalUnmarkedLaw.rational (M N) env
  let P := coefficients k N n large
  let pc := fun (_ : ℕ×ℕ)=>P
  let Z := fun (z : Tape)=>observed (N:=N) k i p z.1.1 z.1.2 (f z.1.1 z.1.2) z.2
  let A₀ := fun (a : ℕ×ℕ) xs=>accept (N:=N) a.1 a.2 (f a.1 a.2) xs
  let rare := fun (a : ℕ×ℕ)=>NativeLateMainOwnRare.rare k N i p a.1 a.2
  let T := fun Q r=>DyadicSearchLaw.completed (remainder k N i p Q r (f Q r))
  let c := centre k N i p
  let E := fun (z : Tape)=>(T z.1.1 z.1.2 z.2/c)^2
  let η := (D N)^(-7*B N)
  let rp := NativeLateMainOwnTailAtFibre.residualPrice
  let C := 16*(16+NativeLateMainFixedResidualMean.nearConstant)
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geom.1) _
  have rp0 : 0≤rp := by norm_num [rp,NativeLateMainOwnTailAtFibre.residualPrice]
  have C0 : 0≤C := by norm_num [C,NativeLateMainFixedResidualMean.nearConstant]
  have loc (a : ℕ×ℕ) (ha : a∈U.support) (h : ¬rare a) :
      P.prob (fun xs=>FiniteRealizedTail.failure (1/3) (P.mean (fun ws=>Z ⟨a,ws⟩)) (Z ⟨a,xs⟩))≤
        4*η+rp*P.mean (fun xs=>E ⟨a,xs⟩) := by
    obtain ⟨hQ,hr⟩ := mem_product.mp ha
    have qu : IsUnit (a.1:ZMod N) := Classical.not_not.mp (fun remove=>h (Or.inl remove))
    have enough : rationalReference k N i p/2≤((rationalPoints k N i p a.1 a.2).card:ℝ) :=
      le_of_not_gt (fun lack=>h (Or.inr lack))
    exact localTail i p n tag deg base large a.1 a.2 hQ hr qu enough
  have mean (a : ℕ×ℕ) (ha : a∈U.support) (h : ¬rare a) :
      0≤P.mean (fun xs=>Z ⟨a,xs⟩) ∧
      |(conditioned P (A₀ a)).mean (fun xs=>Z ⟨a,xs⟩)-P.mean (fun xs=>Z ⟨a,xs⟩)|≤
        P.mean (fun xs=>Z ⟨a,xs⟩)/9 := by
    obtain ⟨hQ,hr⟩ := mem_product.mp ha
    have qu : IsUnit (a.1:ZMod N) := Classical.not_not.mp (fun remove=>h (Or.inl remove))
    have e := setup odd rough i p n tag deg irr mon bd base large a.1 a.2 hQ hr qu
    exact ⟨e.2.1,e.2.2.1.trans ((mul_le_mul_of_nonneg_right shrunk.2 e.2.1).trans_eq (by ring))⟩
  have mixture := FiniteRealizedTail.unmarkedMixture U pc A₀ rare Z E
    (mul_nonneg (by norm_num) η0) rp0 (fun _=>sq_nonneg _) loc mean
  obtain ⟨keep,rb,_⟩ := rareCase odd rough i p tag n deg base large env
  have rarePay : J.prob (fun z=>rare z.1)≤η := by
    have pay : exp (-(1*H N))≤η := by
      simpa only [one_mul,neg_one_mul,rpow_zero,mul_one] using rarePrice
    exact rb.trans pay
  have signedData := signed i p tag rough n deg irr mon bd base
  have cp : 0<c := signedData.1
  have field (Q r : ℕ) : P.mean (fun xs=>(T Q r xs/c)^2)=
      (1/c^2)*FifthOwnFieldCount.finiteMean (sigma k N) N.size (n+2)
        (fun x=>(remainder k N i p Q r (f Q r) x)^2) := by
    let F := fun x : Fin (n+2)→ℤ=>(remainder k N i p Q r (f Q r) x)^2
    have e : (fun xs=>(T Q r xs/c)^2)=(fun xs=>(1/c^2)*DyadicSearchLaw.completed F xs) := by
      funext xs
      dsimp only [T,DyadicSearchLaw.completed,F]
      split
      · rw [div_pow,one_div,div_eq_mul_inv]
        exact mul_comm _ _
      · simp
    rw [e,P.mean_scale]
    congr 1
    exact OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
  have square : J.mean E≤C*η := by
    change (joint U pc).mean (fun z=>(T z.1.1 z.1.2 z.2/c)^2)≤_
    have intEq : (joint U pc).mean (fun z=>(T z.1.1 z.1.2 z.2/c)^2)=
        originalMean (M N) (fun Q r=>P.mean (fun xs=>(T Q r xs/c)^2)) :=
      PhysicalUnmarkedLaw.integrate P (M N) env (fun Q r xs=>(T Q r xs/c)^2)
    rw [intEq]
    simp_rw [field]
    rw [originalScale]
    have r := mul_le_mul_of_nonneg_left signedData.2 (div_nonneg zero_le_one (sq_nonneg c))
    change _≤(1/c^2)*(C*η*c^2) at r
    exact r.trans_eq (by field_simp [cp.ne'])
  let b := 5+rp*C
  have target : J.prob (fun z=>rare z.1)+4*η+rp*J.mean E≤b*η := by
    dsimp only [b]
    linarith only [rarePay,mul_le_mul_of_nonneg_left square rp0]
  have raw : J.prob B₀≤b*η := mixture.1.trans target
  have retained : J.prob A*K.prob B₁≤b*η := mixture.2.trans target
  have min : 0≤b*η := mul_nonneg (add_nonneg (by norm_num) (mul_nonneg rp0 C0)) η0
  have k0 : 0≤K.prob B₁ := K.mean_nonneg (fun _ _=>by split <;> norm_num)
  change J.prob B₀≤(2*b)*η ∧ K.prob B₁≤(2*b)*η
  exact ⟨raw.trans ((le_mul_of_one_le_left min (by norm_num : (1:ℝ)≤2)).trans_eq (by ring)),
    by linarith only [mul_le_mul_of_nonneg_right keep k0,retained]⟩

end NativeLateMainOwnRealizedTail
set_option linter.hashCommand false in
#print axioms NativeLateMainOwnRealizedTail.original
