module

public import ProbeTowerCoarseFibres
public import SmallFactorTreeGuarantee
import all GuardedCantorRecognition

@[expose] public section

/-! Astra 6.2. The weaker fibre count pays the same asymptotic price in
the actual recognizer and the same fair-bit factor tree. -/

set_option linter.hashCommand false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

noncomputable section
namespace ProbeTowerCoarseRecognition
open Polynomial Filter Finset Real GenusTwoCompositeDraw GuardedCantorSpecialize GuardedCantorPopulation
open GuardedCantorRecognition SmallFactorDispatcher SmallFactorPreparation SmallFactorBranch
open SmallFactorTreeGuarantee SmallFactorTreePrice
open scoped Polynomial Classical BigOperators Topology
open private logTop eventualPrices deletionPrice cutoffTop bitTop lossRate amplifiedFromMass secondPrime
  from GuardedCantorRecognition

local notation "coarseMultiplicity" => ProbeTowerCoarseFibres.multiplicity

theorem finiteOrderBlock {size : ℕ → ℝ} (lpp : ProbeTowerCoarseFibres.Fibres size)
    (nonnegative : ∀ p, 0≤size p) {p a q : ℕ}
    [NeZero p] [Fact p.Prime] [Fact (1<p)] [NeZero a] [Fact (1<a)]
    [NeZero q] [Fact q.Prime] [Fact (1<q)] (hp : 8100<p) (attach : p*q∣a) (cop : p.Coprime q)
    {z : ℕ} (cut : smoothCut p≤z) :
    (((((orderSet p).card-p)*⌊size p⌋₊*(p^2/2-(14*p+3))):ℕ):ℝ)/
      (768*(p:ℝ)^8)≤ successMass a z := by
  have p1 : 1≤p := by omega
  have odd : IsUnit (2:ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have e := Nat.le_of_dvd (by decide : 0<2) d
    omega
  obtain ⟨F,E,e,curve,fibres⟩ := lpp p hp
  refine recognitionFromOrderFibres attach cop hp z _ odd F (orderSet p) E e ?_ curve ?_ ?_
  · intro t ht
    obtain ⟨inside,te⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨lo,hi,_,_⟩ := orderCentral p1 inside
    have b := fibres t lo.le hi.le te
    exact_mod_cast (Nat.floor_le (nonnegative p)).trans b
  · exact fun t ht => (orderCentral p1 ht).2.2
  · exact fun _ ht => orderSmooth cut ht

private theorem floorPrice {τ : ℝ} (positive : 0<τ) (small : τ≤1) :
    ∀ᶠ p : ℕ in atTop,
      Real.exp (9*Real.log p/2-τ*time p)≤(⌊coarseMultiplicity p⌋₊:ℝ) := by
  let loglog := Real.tendsto_log_atTop.comp logTop
  filter_upwards [logTop.eventually RecognitionTarget.freqEventually, eventually_ge_atTop (2:ℕ),
    loglog.eventually_ge_atTop (max 200000 (5/τ))] with p cube pbig huge
  let s := Real.log (p:ℝ)
  let w := Real.log s
  let T := time p
  have p2 : (2:ℝ)≤p := by exact_mod_cast pbig
  have sp : 0<s := Real.log_pos (by linarith only [p2])
  have wbig : 200000≤w := (le_max_left _ _).trans huge
  have wp : 0<w := by linarith only [wbig]
  have w3 : w^3≤s := cube
  have t0 : 0≤T := by change 0≤Real.sqrt (s*w); positivity
  have wsq : w^2≤T := by
    change w^2≤Real.sqrt (s*w)
    apply (Real.le_sqrt (sq_nonneg w) (mul_nonneg sp.le wp.le)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right w3 wp.le]
  have ts : T≤s := by
    change Real.sqrt (s*w)≤s
    apply (Real.sqrt_le_left sp.le).mpr
    rw [pow_two]
    have h : w≤s := (Real.log_le_sub_one_of_pos sp).trans (by linarith)
    exact mul_le_mul_of_nonneg_left h sp.le
  have τw : 5≤τ*w := by
    have e : 5/τ≤w := (le_max_right _ _).trans huge
    simpa only [mul_comm] using (div_le_iff₀ positive).mp e
  have τT : 200000+4*w≤τ*T := by
    have h₁ := mul_le_mul_of_nonneg_right τw wp.le
    have h₂ := mul_le_mul_of_nonneg_left wsq positive.le
    nlinarith only [h₁,h₂,wbig]
  let D := 100000*s^4
  have dp : 0<D := by dsimp only [D]; positivity
  have expD : 2*D≤Real.exp (τ*T) := by
    rw [show 2*D=200000*s^4 by dsimp only [D]; ring]
    have pos : 0<200000*s^4 := by positivity
    rw [←Real.exp_log pos,Real.exp_le_exp,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    change Real.log 200000+4*w≤τ*T
    have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200000)
    linarith only [l,τT]
  let B := Real.exp (9*s/2-τ*T)
  have geB : 1≤B := by
    have loss : τ*T≤s := (mul_le_mul_of_nonneg_right small t0).trans (by simpa using ts)
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [loss,sp])
  have m : 2*B≤coarseMultiplicity p := by
    change 2*B≤Real.exp (9*s/2)/D
    apply (le_div_iff₀ dp).mpr
    change 2*Real.exp (9*s/2-τ*T)*D≤_
    rw [Real.exp_sub]
    calc
      _ = (2*D/Real.exp (τ*T))*Real.exp (9*s/2) := by ring
      _ ≤ _ := by
        have z : 2*D/Real.exp (τ*T)≤1 :=
          (div_le_iff₀ (Real.exp_pos (τ*T))).mpr (by simpa only [one_mul] using expD)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right z (Real.exp_pos _).le
  have fl := Nat.lt_floor_add_one (coarseMultiplicity p)
  change B≤(⌊coarseMultiplicity p⌋₊:ℝ)
  linarith only [fl,m,geB]

theorem singleBlock (rh : RiemannHypothesis) (lpp : ProbeTowerCoarseFibres.Fibres coarseMultiplicity) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ p : ℕ in atTop, ∀ (a q : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)]
      [NeZero a] [Fact (1<a)] [NeZero q] [Fact q.Prime] [Fact (1<q)],
      p*q∣a → p.Coprime q → ∀ z,smoothCut p≤z →
        Real.exp (-(1+eps)*time p)≤successMass a z := by
  let τ := min 1 (eps/4)
  have tp : 0<τ := lt_min (by norm_num) (by positivity)
  have t1 : τ≤1 := min_le_left _ _
  have td : τ≤eps/4 := min_le_right _ _
  filter_upwards [eventualPrices rh tp t1, floorPrice tp t1, eventually_ge_atTop (8101:ℕ)] with p prices count hp
  intro a q _ _ _ _ _ _ _ _ pa pc z cut
  have ppos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  obtain ⟨t0,order,_,constant⟩ := prices
  let s := Real.log (p:ℝ)
  let T := time p
  have factor :
      Real.exp (3*s/2-(1+τ)*T)*Real.exp (9*s/2-τ*T) =
        (p:ℝ)^6*Real.exp (-(1+2*τ)*T) := by
    have e : Real.exp (6*s)=(p:ℝ)^6 := by
      rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.exp_nat_mul,show Real.exp s=(p:ℝ) from Real.exp_log ppos]
    rw [←e,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have price :=
    mul_le_mul (mul_le_mul order count (Real.exp_pos _).le (by positivity))
      (deletionPrice (show 8100<p by omega)) (by positivity) (by positivity)
  calc
    _ ≤ Real.exp (-(1+3*τ)*T) := Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right td t0,ep,t0])
    _ = Real.exp (-τ*T)*Real.exp (-(1+2*τ)*T) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ (1/6144)*Real.exp (-(1+2*τ)*T) := mul_le_mul_of_nonneg_right constant (Real.exp_pos _).le
    _ = (Real.exp (3*s/2-(1+τ)*T)/2*Real.exp (9*s/2-τ*T)*((p:ℝ)^2/4))/(768*(p:ℝ)^8) := by
      rw [show Real.exp (3*s/2-(1+τ)*T)/2*Real.exp (9*s/2-τ*T)=
        (Real.exp (3*s/2-(1+τ)*T)*Real.exp (9*s/2-τ*T))/2 by ring,factor]
      field_simp [ppos.ne']
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right price (by positivity)).trans (by
      simpa only [Nat.cast_mul] using finiteOrderBlock lpp (fun q => by unfold ProbeTowerCoarseFibres.multiplicity; positivity)
        (show 8100<p by omega) pa pc cut)

theorem branchAmplification (rh : RiemannHypothesis) (lpp : ProbeTowerCoarseFibres.Fibres coarseMultiplicity) :
    ∀ᶠ y : ℕ in atTop, ∀ (p a q L : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)]
      [NeZero a] [Fact (1<a)] [NeZero q] [Fact q.Prime] [Fact (1<q)],
      cutoff y<p → p≤y → p*q∣a → p.Coprime q →
    2^(128*L)*(badBlock a (cutoff y))^(SmallPart.trials (cutoffBits y) L)≤
      (bitPopulation a)^(SmallPart.trials (cutoffBits y) L) := by
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp
    ((singleBlock rh lpp (by norm_num : 0<(1/2000:ℝ))).and (eventually_ge_atTop (4:ℕ)))
  filter_upwards [cutoffTop.eventually_ge_atTop p₀,bitTop.eventually_ge_atTop 16000] with y ylarge k
  intro p a q L _ _ _ _ _ _ _ _ huge py attach cop
  obtain ⟨lower,p4⟩ := hp₀ p (ylarge.trans huge.le)
  apply amplifiedFromMass k
  exact (lossRate p4 py).trans (by
    have e := lower a q attach cop (cutoff y) (orderCutoff p4 py)
    convert e using 1 <;> norm_num [cutoff])

def DispatcherPrice : Prop :=
  ∀ᶠ y : ℕ in atTop, ∀ (a L : ℕ) (pos : 0<a),
      2^(128*L)*((univ : Finset (Blocks a y L)).filter
        (fun b => badStop y (next a y L pos b))).card ≤ Fintype.card (Blocks a y L)

theorem sharpDispatcher (rh : RiemannHypothesis) (sharp : PublishedFibres) : DispatcherPrice :=
  SmallFactorDispatcher.returnedDyadic rh sharp

theorem returnedDyadic (rh : RiemannHypothesis) (lpp : ProbeTowerCoarseFibres.Fibres coarseMultiplicity) :
    DispatcherPrice := by
  classical
  unfold DispatcherPrice
  filter_upwards [branchAmplification rh lpp] with y price
  intro a L pos
  cases step : prepare a (cutoff y) pos with
  | one h => simp [next,step,badStop]
  | prime h => simp [next,step,badStop]
  | divide d => simp [next,step,badStop]
  | compress w => simp [next,step,badStop]
  | curves gt comp =>
    letI : NeZero a := ⟨by omega⟩
    letI : Fact (1<a) := ⟨gt⟩
    by_cases rough : SmallPart.Rough y a
    · have empty : ∀ b : Blocks a y L,¬badStop y (next a y L pos b) := by
        intro b
        simp only [next,step]
        cases split a y L b <;> simp [badStop,rough]
      simp [empty]
    · unfold SmallPart.Rough at rough
      push_neg at rough
      obtain ⟨p,pr,py,pa⟩ := rough
      have pp := ordinaryPrime pr
      obtain ⟨large,notpower⟩ := curveInputs step pp pa
      obtain ⟨q,qp,qa,cop⟩ := secondPrime gt comp pp pa notpower
      letI : NeZero p := ⟨pp.ne_zero⟩
      letI : Fact p.Prime := ⟨pp⟩
      letI : Fact (1<p) := ⟨pp.one_lt⟩
      letI : NeZero q := ⟨qp.ne_zero⟩
      letI : Fact q.Prime := ⟨qp⟩
      letI : Fact (1<q) := ⟨qp.one_lt⟩
      have price' := price p a q L large py qa cop
      rw [←failedCount,←blockCard] at price'
      have eq : (univ.filter (fun b : Blocks a y L => badStop y (next a y L pos b)))=
          univ.filter (fun b => split a y L b=none) := by
        ext b
        simp only [mem_filter,mem_univ,true_and,next,step]
        cases split a y L b <;> simp [badStop]
        exact fun safe => safe p pr py pa
      rw [eq]
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using price'

theorem allInputs_of_dispatcher (price : DispatcherPrice) :
    ∀ᶠ y : ℕ in atTop,∀(B a L : ℕ)(pos : 0<a)(le : a≤B),
    2^(128*L)*count (fails (y:=y) (L:=L) (h:=B) pos le)≤
      2*a.size*Fintype.card (Coins B y L B) := by
  unfold DispatcherPrice at price
  filter_upwards [price] with y branch
  intro B a L pos le
  exact (runPrice (fun a p => branch a L p) B a pos le le).trans
    (Nat.mul_le_mul_right _ (chargeBits pos))

theorem allInputs (rh : RiemannHypothesis) (lpp : ProbeTowerCoarseFibres.Fibres coarseMultiplicity) :
    ∀ᶠ y : ℕ in atTop,∀(B a L : ℕ)(pos : 0<a)(le : a≤B),
    2^(128*L)*count (fails (y:=y) (L:=L) (h:=B) pos le)≤
      2*a.size*Fintype.card (Coins B y L B) :=
  allInputs_of_dispatcher (returnedDyadic rh lpp)

theorem from_conductor (rh : RiemannHypothesis) (stark : LPPActualClassNumber.StarkInput)
    (finite : LPPActualConductorSharp.FiniteRingInput) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) : DispatcherPrice :=
  returnedDyadic rh (ProbeTowerCoarseFibres.fibres stark finite picard geometry)

theorem primeSquare_noCurves {p z : ℕ} (hp : p.Prime) (pos : 0<p^2)
    (h : 1<p^2) (composite : ¬(p^2).Prime) :
    prepare (p^2) z pos ≠ .curves h composite := by
  intro reached
  have dvd : p ∣ p^2 := dvd_pow_self p (by decide : 2 ≠ 0)
  exact (curveInputs reached hp dvd).2 2 (by decide) rfl

end ProbeTowerCoarseRecognition

#print axioms ProbeTowerCoarseRecognition.allInputs
#print axioms ProbeTowerCoarseRecognition.from_conductor
