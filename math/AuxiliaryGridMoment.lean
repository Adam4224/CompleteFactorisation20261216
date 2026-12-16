module

public import AuxiliaryRationalCells

@[expose] public section

/-! Astra 6.2. A simultaneous squared-population bound on the actual
two-coordinate grid, under the original law of all twenty boxes. -/
noncomputable section
namespace AuxiliaryGridMoment
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPopulation
open AuxiliaryTaggedEnergy AuxiliaryTaggedGrid AuxiliaryOriginalMoment RationalGridEnergy
open AuxiliaryFieldGeometry AuxiliaryActualBudget
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

def cellSize (q p y j M V Q i k : ℕ) (t : ℕ×ZMod q) : ℝ :=
  (RationalPointInverse.raw q Q t.1 p V t.2
    (cell (tagNumerators q y M V p) (numeratorBin j M V p) i)
    (cell (keptDen V q p) (denominatorBin j V) k)).card

theorem allowanceMono {C : ℝ} (C0 : 0≤C) {q j p M V Q i k : ℕ} :
    OriginalSmoothRationalGrid.allowance C Q q (upper j p M V i) (V+1)
      (cell (keptDen V q p) (denominatorBin j V) k)≤
    OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1) (keptDen V q p) := by
  let B := keptDen V q p
  have hb : ((cell B (denominatorBin j V) k).card:ℝ)≤B.card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hn : (upper j p M V i:ℝ)≤tops M V p := Nat.cast_le.mpr (min_le_left _ _)
  unfold OriginalSmoothRationalGrid.allowance
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have r := rpow_le_rpow (Nat.cast_nonneg _) hn (by norm_num [SmoothPrefixTransfer.loss] : (0:ℝ)≤1/2+SmoothPrefixTransfer.loss)
  have a := mul_le_mul_of_nonneg_left r (show 0≤2*(C*(q:ℝ)^SmoothPrefixTransfer.loss) by positivity)
  have b := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb (show 0≤1+((V+1:ℕ):ℝ)/(q:ℝ) by positivity))
  exact mul_le_mul a b (sqrt_nonneg _) (by positivity)

theorem normalized {q p y j M V : ℕ} [NeZero q] {C : ℝ}
    (lo : 0<3*M/4) (ep : 0<envSize M)
    (energy : ((3*M/4:ℕ):ℝ)*(∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑t∈labels q M Q,
      (error C q p y j M V Q i k t)^2)≤price q p y M V) :
    avg q M (fun Q t=>∑i∈range j,∑k∈range j,(error C q p y j M V Q i k t)^2)≤
       price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q) := by
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have lp : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr lo
  unfold avg
  conv_lhs =>
    congr
    · congr
      · rfl
      · ext Q
        rw [sum_comm (s:=labels q M Q) (t:=range j)]
        congr
        · rfl
        · ext i
          rw [sum_comm (s:=labels q M Q) (t:=range j)]
    · rfl
  rw [sum_comm (s:=fieldPrimes M) (t:=range j)]
  have swap (i : ℕ) := sum_comm (s:=fieldPrimes M) (t:=range j)
    (f:=fun Q k=>∑t∈labels q M Q,(error C q p y j M V Q i k t)^2)
  simp_rw [swap]
  apply (div_le_div_iff₀ (mul_pos ep qp) (mul_pos (mul_pos lp ep) qp)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right energy (mul_pos ep qp).le]

theorem cellUpper {q p y j M V Q i k : ℕ} [NeZero q] {C : ℝ}
    (kind : q=1 ∨ q.Prime) (mp : 32≤M) (hQ : Q∈fieldPrimes M) (C0 : 0≤C)
    (A : ((cell (tagNumerators q y M V p) (numeratorBin j M V p) i).card:ℝ)≤
       2048*(tagNumerators q y M V p).card/(j:ℝ))
    (B : ((cell (keptDen V q p) (denominatorBin j V) k).card:ℝ)≤128*(keptDen V q p).card/(j:ℝ))
    (room : 1≤AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2)
    (allow : OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1) (keptDen V q p)≤1)
    (t : ℕ×ZMod q) :
    cellSize q p y j M V Q i k t≤1048577*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2+
      error C q p y j M V Q i k t := by
  let S := cell (tagNumerators q y M V p) (numeratorBin j M V p) i
  let T := cell (keptDen V q p) (denominatorBin j V) k
  let c := OriginalSmoothRationalGrid.reference Q q S T
  let z := OriginalSmoothRationalGrid.allowance C Q q (upper j p M V i) (V+1) T
  let n := cellSize q p y j M V Q i k t
  let m := AuxiliaryTaggedPopulation.reference q p y M V
  have pc := (principal kind mp hQ S T).2
  have ab := mul_le_mul A B (Nat.cast_nonneg _) (show 0≤2048*((tagNumerators q y M V p).card:ℝ)/(j:ℝ) by positivity)
  have upperC : c≤1048576*m/(j:ℝ)^2 := by
    refine pc.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ab (by positivity : (0:ℝ)≤q*(M:ℝ))) (by norm_num : (0:ℝ)≤4)).trans_eq ?_)
    dsimp only [m,AuxiliaryTaggedPopulation.reference]
    ring
  have za : z≤1 := (allowanceMono (j:=j) (i:=i) (k:=k) C0).trans allow
  have e : |n-c|-z≤error C q p y j M V Q i k t := le_max_left _ _
  change 1≤m/(j:ℝ)^2 at room
  change n≤1048577*m/(j:ℝ)^2+error C q p y j M V Q i k t
  calc
    n ≤ c+z+error C q p y j M V Q i k t := by linarith only [e,le_abs_self (n-c)]
    _ ≤ (1048576*m/(j:ℝ)^2+m/(j:ℝ)^2)+_ := add_le_add_left (add_le_add upperC (za.trans room)) _
    _ = _ := by ring

theorem finite {q p y j M V : ℕ} [NeZero q] {C : ℝ}
    (jp : 0<j) (env : 0<envSize M)
    (caps : ∀Q∈fieldPrimes M,∀t∈labels q M Q,∀i∈range j,∀k∈range j,
      cellSize q p y j M V Q i k t≤1048577*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2+error C q p y j M V Q i k t)
    (energy : avg q M (fun Q t=>∑i∈range j,∑k∈range j,(error C q p y j M V Q i k t)^2)≤
      (AuxiliaryTaggedPopulation.reference q p y M V)^2/(j:ℝ)^2) :
    avg q M (fun Q t=>∑i∈range j,∑k∈range j,(cellSize q p y j M V Q i k t)^2)≤
      (2*(1048577:ℝ)^2+2)*(AuxiliaryTaggedPopulation.reference q p y M V)^2/(j:ℝ)^2 := by
  let m := AuxiliaryTaggedPopulation.reference q p y M V
  let x := 1048577*m/(j:ℝ)^2
  let E := fun Q t=>∑i∈range j,∑k∈range j,(error C q p y j M V Q i k t)^2
  let K := 2*(1048577:ℝ)^2*m^2/(j:ℝ)^2
  have jr : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have hm := avgMono (q:=q) (M:=M)
    (f:=fun Q t=>∑i∈range j,∑k∈range j,(cellSize q p y j M V Q i k t)^2)
    (g:=fun Q t=>K+2*E Q t) (by
      intro Q hQ t ht
      have per (i k : ℕ) (hi : i∈range j) (hk : k∈range j) :
          (cellSize q p y j M V Q i k t)^2≤2*x^2+2*(error C q p y j M V Q i k t)^2 := by
        let e := error C q p y j M V Q i k t
        have h : cellSize q p y j M V Q i k t≤x+e := caps Q hQ t ht i hi k hk
        have w := pow_le_pow_left₀ (Nat.cast_nonneg _ : 0≤cellSize q p y j M V Q i k t) h 2
        change (cellSize q p y j M V Q i k t)^2≤(x+e)^2 at w
        change (cellSize q p y j M V Q i k t)^2≤2*x^2+2*e^2
        nlinarith only [w,sq_nonneg (x-e)]
      apply (sum_le_sum (s:=range j) (fun i hi=>sum_le_sum (s:=range j) (fun k hk=>per i k hi hk))).trans_eq
      simp only [E,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
      dsimp only [K,x]
      field_simp [jr.ne'] <;> ring)
  rw [avgAdd,avgScale] at hm
  have c := avgConst (q:=q) (c:=K) (by dsimp only [K];positivity) env
  apply hm.trans ((add_le_add c (mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ)≤2))).trans_eq ?_)
  dsimp only [K,m]
  ring

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests r N q p →
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    let j := mesh N
    avg q M (fun Q t=>∑i∈range j,∑k∈range j,(cellSize q p y j M V Q i k t)^2)≤
       (2*(1048577:ℝ)^2+2)*(ref r N q p)^2/(j:ℝ)^2 := by
  obtain ⟨C,C0,integrate⟩ := AuxiliaryTaggedGrid.integrated grh
  have m := heightTop d constants.1
  filter_upwards [AuxiliaryFieldAllowance.actual row C0,AuxiliaryActualBudget.actual rh row,
    AuxiliaryActualBudget.trueReference rh row,requestCaps row,m.eventually_ge_atTop 32,m.eventually priceSmall,
    AuxiliaryActualBudget.space d (value r.width) constants.1 (realRow row).1,
    AuxiliaryActualBudget.space mainD 2048 constants.2.2.1 (by norm_num),
    AuxiliaryActualBudget.space mainD a constants.2.2.1 constants.2.1,
    AuxiliaryRationalCells.numerators rh row,AuxiliaryRationalCells.denominators rh row,
    MainInternalRationalCells.meshLog (show (0:ℝ)<1/1000 by norm_num),meshRanges,timeTop.eventually_gt_atTop 0]
    with N allow paid floor caps mp pm Vc cap ac An Bn meshL meshInfo Hn
  intro q p inst pp pc cond req M V y j
  have jp : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have jr : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have j2 := pow_pos jr 2
  have z := caps q p (NeZero.pos q) pp req
  have sh := max_le (max_le (z.2.2.trans cap.2) (z.2.1.trans cap.2)) (max_le ac.2 Vc.2)
  have e0 : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le mp) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le mp))))).trans_le (envLower rh mp pm)
  have small : (j:ℝ)^2≤exp ((1/100:ℝ)*H N) := by
    apply (log_le_log_iff j2 (exp_pos _)).mp
    rw [log_pow,log_exp]
    change log (j:ℝ)≤1/1000*H N at meshL
    norm_num only [Nat.cast_ofNat]
    linarith only [meshL,Hn]
  have proj : (j:ℝ)^2≤ref r N q p := small.trans ((exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (1/100:ℝ)≤72/100) Hn.le)).trans (floor q p pp cond req))
  have kind := cond.imp_right And.left
  have energy := normalized (by omega : 0<3*M/4) e0 (integrate q p y j M V jp (Nat.pow_pos (by decide))
    ((by decide : 0<32).trans_le mp) pp kind pc sh)
  apply finite (C:=C) jp e0
  · intro Q hQ t _ i _ k _
    exact cellUpper kind mp hQ C0 (An q p pp z.2.2 cond i) (Bn q p k)
      ((one_le_div j2).mpr proj) (allow q p (NeZero.pos q) z.2.1 Q hQ) t
  · apply energy.trans ((paid q p pp cond req).trans ?_)
    have g := mul_le_mul_of_nonneg_left small (exp_pos (-(71/100:ℝ)*H N)).le
    rw [←exp_add] at g
    have p1 := g.trans (exp_le_one_iff.mpr (by linarith only [Hn] : -(71/100:ℝ)*H N+1/100*H N≤0))
    have b := mul_le_mul_of_nonneg_right p1 (sq_nonneg (ref r N q p))
    apply (le_div_iff₀ j2).mpr
    change _≤(ref r N q p)^2
    calc
      _ = (exp (-(71/100:ℝ)*H N)*(j:ℝ)^2)*(ref r N q p)^2 := by ring
      _ ≤ _ := b.trans_eq (one_mul _)

end AuxiliaryGridMoment
#print axioms AuxiliaryGridMoment.actual
#print axioms AuxiliaryGridMoment.normalized
#print axioms AuxiliaryGridMoment.finite
