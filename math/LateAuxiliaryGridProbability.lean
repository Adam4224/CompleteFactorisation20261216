module

public import AuxiliaryRationalGridException
public import LateAuxiliaryRationalCells
public import LateAuxiliaryWeightedProjection
public import LateAuxiliaryMarkNormalization
public import AuxiliaryClosePairs

@[expose] public section

/-! Astra 6.2. Close-pair population of the true late auxiliary boxes,
including the absolute grid residual on all prospective and marked fibres. -/
noncomputable section
namespace LateAuxiliaryGridProbability
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliaryFieldGeometry
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWeightedProjection
open FifthOwnRationalPopulation (mesh meshRanges timeTop envLower primePrice tops)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 7600000
set_option maxRecDepth 17000

theorem grid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      let M := fieldHeight j N
      let V := widthAt j r N
      let y := baseCut j N
      let J := mesh N
      avg q M (AuxiliaryRationalGridException.bad (q:=q) p y J M V)≤exp (-(reserve j/4)*H N) := by
  obtain ⟨C,C0,integrate⟩ := AuxiliaryTaggedGrid.integrated grh
  obtain ⟨b0,d0,_⟩ := scalePos late r
  have step := LateAuxiliaryRows.all late r row
  have e0 := (b0.trans_le step.childLower).trans step.room
  have md : 0<mainD := by norm_num [mainD]
  let ht := heightTop (du j) d0
  let eta := reserve j/4
  have et := div_pos (LateAuxiliaryRows.reservePos j) (by norm_num : (0:ℝ)<4)
  have changeM := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [LateAuxiliaryWeightedSieve.overhead (du j) r.width 1 eta d0 e0 (by norm_num) et,
    ht.eventually_ge_atTop 32,ht.eventually priceSmall,changeM.eventually_ge_atTop (8*C),
    requestCaps late row,mLower rh late row,
    alphabetPower (du j) mainD 2048 (1/8) d0 md (by norm_num) (by norm_num),
    alphabetPower (du j) (du j) r.width (1/8) d0 d0 e0 (by norm_num),
    LateAuxiliaryWeightedSieve.space (du j) (du j) r.width d0 d0 e0,
    LateAuxiliaryWeightedSieve.space (du j) mainD 2048 d0 md (by norm_num),
    LateAuxiliaryWeightedSieve.space (du j) mainD (base j) d0 md b0,
    LateAuxiliaryRationalCells.numerators rh late row,LateAuxiliaryRationalCells.denominators rh late row,
    MainInternalRationalCells.meshLog (half_pos et),meshRanges,timeTop.eventually_gt_atTop 0] with N
    overhead M32 Mprice cs caps room qs vs Vc cap ac An Bn meshL meshInfo Hn
  intro q p inst pp pc cond req M V y J
  let m := reference j r N q p
  have jp : 0<J := (by decide : 0<2).trans_le meshInfo.1
  have jr : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have j2 := pow_pos jr 2
  have z := caps q p (NeZero.pos q) pp req
  have sh := max_le (max_le (z.2.2.trans cap.2) (z.2.1.trans cap.2)) (max_le ac.2 Vc.2)
  have e : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  have js : (J:ℝ)^2≤exp (eta*H N) := by
    apply (log_le_log_iff j2 (exp_pos _)).mp
    rw [log_pow,log_exp]
    change log (J:ℝ)≤(eta/2)*H N at meshL
    norm_num only [Nat.cast_ofNat]
    linarith only [meshL]
  have ms := room q p pp cond req
  have proj : (J:ℝ)^2≤m :=
    js.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by dsimp only [eta];linarith only [LateAuxiliaryRows.reservePos j]) Hn.le)).trans ms)
  have kind := cond.imp_right And.left
  have loM : 0<3*M/4 := by
    have hp : 32≤M := M32
    omega
  have energy := AuxiliaryGridMoment.normalized loM e
    (integrate q p y J M V jp (Nat.pow_pos (by decide)) ((by decide : 0<32).trans_le M32) pp kind pc sh)
  apply AuxiliaryRationalGridException.finite (C:=C) jp ((exp_pos _).trans_le ms)
  · intro Q hQ t _ i _ k _
    have v0 : 0<V := Nat.pow_pos (by decide)
    have allowed := AuxiliaryFieldAllowance.finite (p:=p) C0 M32 (NeZero.pos q) v0 hQ cs
      ((Nat.cast_le.mpr z.2.1).trans qs) vs
    exact AuxiliaryGridMoment.cellUpper kind M32 hQ C0 (An q p pp z.2.2 cond i) (Bn q p k)
      ((one_le_div j2).mpr proj) allowed t
  · let L := 4224*log (M:ℝ)*((tops M V p*V).size:ℝ)
    have paid : price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤L*m :=
      AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh (NeZero.pos q) M32 Mprice Vc.1
    have o := overhead p
    rw [one_mul] at o
    have m0 : 0≤m := (exp_pos _).le.trans ms

    have j4 : (J:ℝ)^4≤exp ((2*eta)*H N) := calc
      _ = ((J:ℝ)^2)^2 := by ring
      _ ≤ (exp (eta*H N))^2 := pow_le_pow_left₀ (sq_nonneg _) js 2
      _ = _ := by rw [pow_two,←exp_add];congr 1;ring
    have grow : L*(J:ℝ)^4≤exp ((3*eta)*H N) :=
      (mul_le_mul o j4 (by positivity) (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)
    have pay : exp ((3*eta)*H N)≤exp (-eta*H N)*m := calc
      _ = exp (-eta*H N)*exp (reserve j*H N) := by rw [←exp_add];congr 1;dsimp only [eta];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ms (exp_pos _).le
    apply energy.trans (paid.trans ((le_div_iff₀ (pow_pos jr 4)).mpr ?_))
    calc
      _ = (L*(J:ℝ)^4)*m := by ring
      _ ≤ (exp (-eta*H N)*m)*m := mul_le_mul_of_nonneg_right (grow.trans pay) m0
      _ = _ := by change _=exp (-eta*H N)*m^2;ring

end LateAuxiliaryGridProbability
set_option linter.hashCommand false in
#print axioms LateAuxiliaryGridProbability.grid
