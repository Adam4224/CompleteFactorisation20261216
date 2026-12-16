module

public import LateMainSourceCleanBand

@[expose] public section

/-! Astra 6.2. The source debit in the required powers of the input
scale, with all five source windows on the same physical field. -/
noncomputable section
namespace LateMainSourceRate
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Bands)
open NativeLateMainSchedule (childCeiling)
open NativeLateMainJointLaw (Tape law accepted)
open NativeLateMainRootTape (originalSampler)
open FifthIncomingPublic (BaseFamily markedMean)
open MainPrivateGenusLimit (Rough)
open LateMainSourceFirstStep (Child)
open LateMainSourceCleanPoint (Bad charge charge_pos)
open LateMainSourceCleanBand (fraction ownCharge debitBudget)
open FifthOwnRationalPopulation (rootScale workScale rootIdentity)
open FifthHighBoxes (E)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical BigOperators
set_option maxHeartbeats 7600000
set_option maxRecDepth 22000

theorem harmonicPrice {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s →
      1+log (childCeiling k N i:ℝ)≤(D N)^(3:ℝ) := by
  filter_upwards [NativeLateMainSchedule.actualBands late,MainInternalPhysicalScale.bounds,
    geometry,Dtop.eventually_ge_atTop 2,FifthOwnRationalPopulation.workTop.eventually_ge_atTop 0]
    with N b bounds g D2 W0
  intro i s hs
  have r := (b i s hs).rootSmall
  have top : E (topBits N)≤(698/1000:ℝ)*workScale N := bounds.top
  have x1 : 1≤rootScale N := one_le_rpow g.1 (by norm_num)
  have root := (le_mul_of_one_le_left W0 x1).trans_eq (rootIdentity g.1 g.2.1)
  have logN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have dn : 0≤D N := zero_le_one.trans g.1
  have sq : log (N:ℝ)≤(D N)^2 := by rw [logN,pow_two];exact mul_le_mul_of_nonneg_left g.2.2.2.2 dn
  rw [show (D N)^(3:ℝ)=(D N)^3 by norm_cast]
  nlinarith only [r,top,W0,root,sq,one_le_pow₀ (n := 2) g.1,mul_le_mul_of_nonneg_right D2 (sq_nonneg (D N))]

theorem price {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s → ∀m : Child k N i→ℝ,
      (∑q : Child k N i,m q/(q.val:ℝ))≤(D N)^(-3*B N) →
      ownCharge*(D N)^(-7*B N)+charge*debitBudget k N i m≤(D N)^(-(11/4:ℝ)*B N) := by
  let C:=LateMainSourceSelection.charge
  let K:=ownCharge+charge*(3+6*sqrt C)
  filter_upwards [harmonicPrice late,geometry,Dtop.eventually_ge_atTop K] with N harm g large
  intro i s band m h
  have Dp : 0<D N := zero_lt_one.trans_le g.1
  have C0 : 0≤C := by
    have h := PhysicalLateMainPrices.Cpos
    change 0≤8*(10+65536*(16*PhysicalLateMainPrices.C))
    linarith only [h]
  have OC0 : 0≤ownCharge := by
    norm_num [ownCharge,NativeLateMainOwnRealizedTail.charge,NativeLateMainOwnTailAtFibre.residualPrice,
      NativeLateMainFixedResidualMean.nearConstant]
  have Blarge : (1000:ℝ)≤B N := by
    unfold B
    have u : (10:ℝ)≤10+N.size.size := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) u 3
    norm_num at v
    exact v
  let e:=-(11/4:ℝ)*B N
  let u:=(D N)^(e-1)
  have u0 : 0≤u := rpow_nonneg Dp.le _
  have Csqrt : sqrt (C*(D N)^(-7*B N))=sqrt C*(D N)^(-(7/2:ℝ)*B N) := by
    rw [sqrt_mul C0,sqrt_eq_rpow ((D N)^(-7*B N)),←rpow_mul Dp.le]
    congr 1
    ring
  have a : (D N)^(-7*B N)≤u := rpow_le_rpow_of_exponent_le g.1 (by dsimp only [e];linarith only [Blarge])
  have b : (D N)^(130:ℝ)*(D N)^(-3*B N)≤u := by
    rw [←rpow_add Dp]
    exact rpow_le_rpow_of_exponent_le g.1 (by dsimp only [e];linarith only [Blarge])
  have c : (D N)^(130:ℝ)*((D N)^(-(7/2:ℝ)*B N)*(D N)^(3:ℝ))≤u := by
    rw [←rpow_add Dp,←rpow_add Dp]
    exact rpow_le_rpow_of_exponent_le g.1 (by dsimp only [e];linarith only [Blarge])
  have d : debitBudget k N i m≤(3+6*sqrt C)*u := calc
    _ ≤ (D N)^(130:ℝ)*(3*(D N)^(-3*B N)+
        6*(sqrt C*(D N)^(-(7/2:ℝ)*B N))*(D N)^(3:ℝ)) := by
      dsimp only [debitBudget]
      rw [show LateMainSourceSelection.charge=C from rfl,Csqrt]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg Dp.le _)
      exact add_le_add (mul_le_mul_of_nonneg_left h (by norm_num))
        (mul_le_mul_of_nonneg_left (harm i s band) (by positivity))
    _ = 3*((D N)^(130:ℝ)*(D N)^(-3*B N))+
        (6*sqrt C)*((D N)^(130:ℝ)*((D N)^(-(7/2:ℝ)*B N)*(D N)^(3:ℝ))) := by ring
    _ ≤ 3*u+6*sqrt C*u := add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_le_mul_of_nonneg_left c (by positivity))
    _ = _ := by ring
  calc
    _ ≤ ownCharge*u+charge*((3+6*sqrt C)*u) := add_le_add (mul_le_mul_of_nonneg_left a OC0)
      (mul_le_mul_of_nonneg_left d charge_pos.le)
    _ = K*u := by dsimp only [K];ring
    _ ≤ D N*u := mul_le_mul_of_nonneg_right large u0
    _ = (D N)^e := by
      dsimp only [u]
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dp]
      congr 1
      ring

private theorem markov {Ω : Type*} (P : Law Ω) (F : Ω→ℝ) (nonneg : ∀x,0≤F x) :
    P.prob (fun x=>1/4<F x)≤4*P.mean F := by
  rw [Law.prob,←P.mean_scale]
  apply P.mono
  intro x _
  split
  · rename_i h
    linarith only [h]
  · exact mul_nonneg (by norm_num) (nonneg x)

theorem oneBand {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(i : Fin 5) (s : ℕ),Bands N i s →
    ∀(n : ℕ),n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)),
    let f:=base.form
    let P:=law k N (M N) (n+2) large env
    let A:=accepted (N:=N) f
    let K:=conditioned P A
    ∀bad : Bad (fun q : Child k N i=>q.val),
      let m:=fun q : Child k N i=>markedMean (originalSampler k N large) (M N) f (q:=q.val)
        (fun Q r t xs=>if bad q Q r t xs then 1 else 0)
      (∑q : Child k N i,m q/(q.val:ℝ))≤(D N)^(-3*B N) →
      P.prob (fun z=>1/4<fraction false i s large f bad z)≤4*(D N)^(-(11/4:ℝ)*B N) ∧
      K.prob (fun z=>1/4<fraction true i s large f bad z)≤8*(D N)^(-(11/4:ℝ)*B N) := by
  filter_upwards [LateMainSourceCleanBand.both late rh grh,price late] with N means price
  intro nz odd rough i s band n deg G irr mon bd base large env f P A K bad m mass
  obtain ⟨J,J'⟩:=means odd rough i s band n deg irr mon bd base large env bad
  have step := price i s band m mass
  have pos (retained : Bool) (z : Tape) : 0≤fraction retained i s large f bad z :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨(markov P _ (pos false)).trans
      (mul_le_mul_of_nonneg_left (J.trans step) (by norm_num)),
    (markov K _ (pos true)).trans ((mul_le_mul_of_nonneg_left
      (J'.trans (mul_le_mul_of_nonneg_left step (by norm_num))) (by norm_num)).trans_eq (by ring))⟩

end LateMainSourceRate
set_option linter.hashCommand false in
#print axioms LateMainSourceRate.oneBand
