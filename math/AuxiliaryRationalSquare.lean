module

public import AuxiliarySquareExpansion
public import AuxiliaryExceptionalDensity

@[expose] public section

/-! Astra 6.2. Integration of the auxiliary diagonal, nearly parallel,
and separated terms against the original rational and root marks. -/
noncomputable section
namespace AuxiliaryRationalSquare
open Filter Real Finset IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryOriginalMoment
open AuxiliaryTaggedEnergy AuxiliaryFieldGeometry AuxiliaryActualBudget
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1900000

theorem prices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    let M := height d N
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    let m := ref R N q p
    let count := AuxiliaryOriginalMoment.count q p y M V
    0<envSize M ∧ 0<m ∧ avg q M count≤41*m ∧ avg q M (fun Q t=>(count Q t)^2)≤40*m^2 ∧
    avg q M (AuxiliaryClosePairs.count N q p y M V)≤13*(2*(1048577:ℝ)^2+2)*m^2/(mesh N:ℝ) := by
  have top := heightTop d constants.1
  filter_upwards [AuxiliaryActualRationalLaw.actual rh grh row,AuxiliaryClosePairs.actual rh grh row,
    trueReference rh row,top.eventually_ge_atTop 32,top.eventually priceSmall] with N law close floor m32 paid
  intro q p inst pp pc cond req M V y m count
  have mp := (exp_pos _).trans_le (floor q p pp cond req)
  have env : 0<envSize M := (show (0:ℝ)<(M:ℝ)^2/(64*log (M:ℝ)) from
    div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32))) (mul_pos (by norm_num)
      (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le m32))))).trans_le (envLower rh m32 paid)
  have mom := (law q p pp pc cond req).2
  rw [fullMoment pc] at mom
  have first := avgMono (q:=q) (M:=M) (f:=count) (g:=fun Q t=>(1/m)*(count Q t)^2+m)
    (fun Q _ t _=>by
      let x := count Q t
      change x≤(1/m)*x^2+m
      rw [show (1/m)*x^2+m=(x^2+m^2)/m by field_simp [mp.ne'] <;> ring]
      exact (le_div_iff₀ mp).mpr (by nlinarith only [sq_nonneg (x-m),sq_nonneg (x+m),sq_nonneg x,sq_nonneg m]))
  rw [avgAdd,avgScale] at first
  have product := mul_le_mul_of_nonneg_left mom (one_div_nonneg.mpr mp.le)
  have paid : (1/m)*(40*m^2)=40*m := by field_simp [mp.ne'] <;> ring
  change (1/m)*avg q M (fun Q t=>(count Q t)^2)≤(1/m)*(40*m^2) at product
  rw [paid] at product
  exact ⟨env,mp,first.trans ((add_le_add product (avgConst mp.le env)).trans_eq (by ring)),mom,
    close q p pp pc cond req⟩

theorem integrate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (C K : ℝ) (C0 : 0≤C) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    ∀(b : ℝ) (F W : ℕ→(ℕ×ZMod q)→ℝ),0≤b →
    let M := height d N
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    let m := ref R N q p
    let acc := (D N)^C
    let eta := (D N)^(-8*B N+K)+(D N)^(-8*B N)
    let cnt := AuxiliaryOriginalMoment.count q p y M V
    let close := AuxiliaryClosePairs.count N q p y M V
    (∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤W Q t ∧ W Q t≤3 ∧
      F Q t≤1+(acc*b)*cnt Q t+(acc*b^2)*close Q t+(eta*b^2)*(cnt Q t)^2) →
    avg q M (fun Q t=>W Q t*F Q t)≤3+123*acc*(m*b)+(D N)^(-7*B N)*(m*b)^2 := by
  filter_upwards [prices rh grh row,OriginalMainWeightedAggregate.offDiagonalWith C K 40 C0 K0 (by norm_num),
    geometry] with N law pay geom
  intro q p inst pp pc cond req b F W b0 M V y m acc eta cnt close per
  obtain ⟨env,_,first,second,near⟩ := law q p pp pc cond req
  have a0 : 0≤acc := rpow_nonneg (zero_le_one.trans geom.1) _
  have e0 : 0≤eta := add_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (rpow_nonneg (zero_le_one.trans geom.1) _)
  let A : ℝ := 13*(2*(1048577:ℝ)^2+2)
  have sum := avgMono (M:=M) (q:=q) (f:=fun Q t=>W Q t*F Q t)
    (g:=fun Q t=>3+3*(acc*b)*cnt Q t+3*(acc*b^2)*close Q t+3*(eta*b^2)*(cnt Q t)^2)
    (fun Q hQ t ht=>by
      have z := per Q hQ t ht
      have c0 : 0≤cnt Q t := Nat.cast_nonneg _
      have l0 : 0≤close Q t := Nat.cast_nonneg _
      have u := z.2.2
      have pay0 : 0≤1+(acc*b)*cnt Q t+(acc*b^2)*close Q t+(eta*b^2)*(cnt Q t)^2 := by positivity
      exact (mul_le_mul_of_nonneg_left u z.1).trans
        ((mul_le_mul_of_nonneg_right z.2.1 pay0).trans_eq (by ring)))
  rw [avgAdd,avgAdd,avgAdd,avgScale,avgScale,avgScale] at sum
  have n₁ := mul_le_mul_of_nonneg_left first (show 0≤3*(acc*b) by positivity)
  have n₂ := mul_le_mul_of_nonneg_left near (show 0≤3*(acc*b^2) by positivity)
  have n₃ := mul_le_mul_of_nonneg_left second (show 0≤3*(eta*b^2) by positivity)
  have all := sum.trans (add_le_add (add_le_add (add_le_add (avgConst (by norm_num : (0:ℝ)≤3) env) n₁) n₂) n₃)
  have budget := mul_le_mul_of_nonneg_right pay (sq_nonneg (m*b))
  change 3*(A*acc/(mesh N:ℝ)+40*eta)*(m*b)^2≤_ at budget
  have id : 3+3*(acc*b)*(41*m)+3*(acc*b^2)*(A*m^2/(mesh N:ℝ))+3*(eta*b^2)*(40*m^2)=
      3+123*acc*(m*b)+3*(A*acc/(mesh N:ℝ)+40*eta)*(m*b)^2 := by ring
  exact all.trans (id.le.trans (add_le_add_right budget _))

theorem relativeDebt : ∀ᶠ N : ℕ in atTop,∀T : ℝ,exp ((1/10^9:ℝ)*H N)≤T →
    3+123*(D N)^(600011:ℝ)*T+(D N)^(-7*B N)*T^2≤2*(D N)^(-7*B N)*T^2 := by
  filter_upwards [OriginalWeightedExcess.exponentialReserve 7 600013 (1/10^9)
    (by norm_num) (by norm_num) (by norm_num),Dtop.eventually_ge_atTop 32,geometry] with N debt large geo
  intro T ht
  let P := (D N)^(600011:ℝ)
  let C := (D N)^(600013:ℝ)
  have Dp := zero_lt_one.trans_le geo.1
  have Tp := (exp_pos _).trans_le ht
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg Dp.le _) (zero_le_one.trans geo.2.1)
  have T1 := (one_le_exp (mul_nonneg (by norm_num : (0:ℝ)≤1/10^9) H0)).trans ht
  have P1 : 1≤P := one_le_rpow geo.1 (by norm_num)
  have C126 : 126*P≤C := by
    have d : 126≤(D N)^(2:ℝ) := by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,rpow_natCast]
      nlinarith only [large,sq_nonneg (D N-32)]
    exact (mul_le_mul_of_nonneg_right d (zero_le_one.trans P1)).trans_eq (by
      dsimp only [P,C];rw [←rpow_add Dp];norm_num)
  have first : 3+123*P*T≤C*T := by
    have t := mul_le_mul_of_nonneg_right C126 Tp.le
    have z := one_le_mul_of_one_le_of_one_le P1 T1
    nlinarith only [t,z]
  have inv : 1/T≤exp (-(1/10^9:ℝ)*H N) := by
    rw [show -(1/10^9:ℝ)*H N=-((1/10^9:ℝ)*H N) by ring,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ht
  have pay := mul_le_mul_of_nonneg_left (inv.trans debt) (rpow_nonneg Dp.le (600013:ℝ))
  have rate : C*(D N)^(-(7*B N+600013))=(D N)^(-7*B N) := by
    dsimp only [C];rw [←rpow_add Dp];congr 1;ring
  rw [rate] at pay
  have p := mul_le_mul_of_nonneg_right pay (sq_nonneg T)
  have cancel : C*(1/T)*T^2=C*T := by field_simp [Tp.ne'] <;> ring
  rw [cancel] at p
  change 3+123*P*T+(D N)^(-7*B N)*T^2≤2*(D N)^(-7*B N)*T^2
  nlinarith only [first,p]


end AuxiliaryRationalSquare
#print axioms AuxiliaryRationalSquare.prices
#print axioms AuxiliaryRationalSquare.integrate
#print axioms AuxiliaryRationalSquare.relativeDebt
