module

public import AuxiliaryOriginalMoment

@[expose] public section

/-! Astra 6.2. The full rational second moment and the admissible lower
tail on the original finite field/offset/slope draw in all twenty boxes. -/
noncomputable section
namespace AuxiliaryActualRationalLaw
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedPoints
open AuxiliaryTaggedEnergy AuxiliaryFieldGeometry AuxiliaryActualBudget AuxiliaryOriginalMoment
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

def failures (q p y M V Q : ℕ) (t : ℕ×ZMod q) : ℝ :=
  if count q p y M V Q t<AuxiliaryTaggedPopulation.reference q p y M V/2 then 1 else 0

theorem finite {q p y M V : ℕ} [NeZero q] {C κ : ℝ}
    (qkind : q=1 ∨ q.Prime) (pc : p.Coprime q) (mp : 32≤M) (env : 0<envSize M)
    (kap : κ≤1) (floor : 4≤AuxiliaryTaggedPopulation.reference q p y M V)
    (allow : ∀Q∈fieldPrimes M,OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1)
      (AuxiliaryTaggedPopulation.keptDen V q p)≤1)
    (energy : ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈labels q M Q,(excess C q p y M V Q t)^2)≤price q p y M V)
    (paid : price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤κ*(AuxiliaryTaggedPopulation.reference q p y M V)^2) :
    let m := AuxiliaryTaggedPopulation.reference q p y M V
    avg q M (failures q p y M V)≤16*κ ∧
    originalMean M (fun Q r=>∑s : ZMod q,(count q p y M V Q (r,s))^2)/(q:ℝ)≤40*m^2 := by
  intro m
  let E := excess C q p y M V
  have m0 : 0<m := (by norm_num : (0:ℝ)<4).trans_le floor
  have mpos := sq_pos_of_pos m0
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let L : ℝ := (3*M/4:ℕ)
  have Lp : 0<L := Nat.cast_pos.mpr (by omega)
  have meanE : avg q M (fun Q t=>(E Q t)^2)≤κ*m^2 := by
    refine le_trans ?_ paid
    apply (div_le_div_iff₀ (mul_pos env q0) (mul_pos (mul_pos Lp env) q0)).mpr
    have b := mul_le_mul_of_nonneg_right energy (mul_pos env q0).le
    change (∑Q∈fieldPrimes M,∑t∈labels q M Q,(E Q t)^2)*(L*envSize M*q)≤price q p y M V*(envSize M*q)
    convert b using 1; ring
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) :
      (m^2/16)*failures q p y M V Q t≤(E Q t)^2 ∧
      (count q p y M V Q t)^2≤2*((17/4:ℝ)*m)^2+2*(E Q t)^2 := by
    let n := count q p y M V Q t
    let c := OriginalSmoothRationalGrid.reference Q q (tagNumerators q y M V p) (AuxiliaryTaggedPopulation.keptDen V q p)
    let z := OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1) (AuxiliaryTaggedPopulation.keptDen V q p)
    have P := principal qkind mp hQ (tagNumerators q y M V p) (AuxiliaryTaggedPopulation.keptDen V q p)
    change m≤c ∧ c≤4*m at P
    have xc : |n-c|-z≤E Q t := le_max_left _ _
    have zp : z≤1 := allow Q hQ
    constructor
    · unfold failures
      split
      · rename_i fail
        change n<m/2 at fail
        have a : m/4≤E Q t := by linarith only [xc,zp,P.1,fail,neg_le_abs (n-c),floor]
        have b := pow_le_pow_left₀ (div_nonneg m0.le (by norm_num : (0:ℝ)≤4)) a 2
        nlinarith only [b]
      · simpa only [mul_zero] using sq_nonneg (E Q t)
    · have lb : n≤(17/4:ℝ)*m+E Q t := by linarith only [xc,zp,P.2,floor,le_abs_self (n-c)]
      have en : 0≤n := Nat.cast_nonneg _
      have sq := pow_le_pow_left₀ en lb 2
      nlinarith only [sq,sq_nonneg ((17/4:ℝ)*m-E Q t)]
  have bad := avgMono (q:=q) (M:=M) (f:=fun Q t=>(m^2/16)*failures q p y M V Q t)
    (g:=fun Q t=>(E Q t)^2) (fun Q hQ t _=>(per Q hQ t).1)
  rw [avgScale] at bad
  have high := avgMono (q:=q) (M:=M) (f:=fun Q t=>(count q p y M V Q t)^2)
    (g:=fun Q t=>2*((17/4:ℝ)*m)^2+2*(E Q t)^2) (fun Q hQ t _=>(per Q hQ t).2)
  rw [avgAdd,avgScale q M 2 (fun Q t=>(E Q t)^2)] at high
  have c0 := avgConst (q:=q) (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg ((17/4:ℝ)*m))) env
  have b2 := mul_le_mul_of_nonneg_right kap mpos.le
  refine ⟨(le_of_mul_le_mul_left (a:=m^2/16) ?_ (div_pos mpos (by norm_num))),?_⟩
  · exact (bad.trans meanE).trans_eq (by ring)
  · rw [fullMoment pc]
    apply high.trans
    have r := add_le_add c0 (mul_le_mul_of_nonneg_left (meanE.trans b2) (by norm_num : (0:ℝ)≤2))
    apply r.trans
    nlinarith only [sq_nonneg m]

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests r N q p →
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    avg q M (failures q p y M V)≤16*exp (-(71/100:ℝ)*H N) ∧
    originalMean M (fun Q t=>∑s : ZMod q,(count q p y M V Q (t,s))^2)/(q:ℝ) ≤40*(ref r N q p)^2 := by
  obtain ⟨C,c0,integ⟩ := integrated grh
  have m := heightTop d constants.1
  filter_upwards [AuxiliaryFieldAllowance.actual row c0,AuxiliaryActualBudget.actual rh row,
    trueReference rh row,requestCaps row,m.eventually_ge_atTop 32,m.eventually priceSmall,
    space d (value r.width) constants.1 (realRow row).1,space mainD 2048 constants.2.2.1 (by norm_num),
    space mainD a constants.2.2.1 constants.2.1,timeTop.eventually_ge_atTop 10] with N allow paid floor caps mp pm Vc cap ac Hn
  intro q p inst pp pc cond req M V y
  have qp := NeZero.pos q
  have z := caps q p qp pp req
  have sh := max_le (max_le (z.2.2.trans cap.2) (z.2.1.trans cap.2)) (max_le ac.2 Vc.2)
  have e0 : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le mp) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le mp))))).trans_le (envLower rh mp pm)
  have f : 4≤ref r N q p := by
    have b := add_one_le_exp ((72/100:ℝ)*H N)
    exact (by linarith only [Hn,b] : 4≤exp ((72/100:ℝ)*H N)).trans (floor q p pp cond req)
  have kind := cond.imp_right And.left
  exact finite kind pc mp e0 (exp_le_one_iff.mpr (by linarith only [Hn])) f (allow q p qp z.2.1)
    (integ q p y M V ((by decide : 0<32).trans_le mp) pp kind pc sh) (paid q p pp cond req)

theorem overReference (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {r : Row} (row : r∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q p : ℕ) [NeZero q],0<p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests r N q p →
    let M := height d N
    let V := alphabet d (value r.width) N
    let y := alphabet mainD a N
    avg q M (failures q p y M V)≤16*(exp ((1/(4*10^9):ℝ)*H N)/ref r N q p) := by
  obtain ⟨C,c0,integ⟩ := integrated grh
  have m := heightTop d constants.1
  filter_upwards [AuxiliaryFieldAllowance.actual row c0,AuxiliaryActualBudget.overhead row (1/(4*10^9)) (by norm_num),
    trueReference rh row,requestCaps row,m.eventually_ge_atTop 32,m.eventually priceSmall,
    space d (value r.width) constants.1 (realRow row).1,space mainD 2048 constants.2.2.1 (by norm_num),
    space mainD a constants.2.2.1 constants.2.1,timeTop.eventually_ge_atTop 10] with N allow poly floor caps mp pm Vc cap ac Hn
  intro q p inst pp pc cond req M V y
  have qp := NeZero.pos q
  have z := caps q p qp pp req
  have sh := max_le (max_le (z.2.2.trans cap.2) (z.2.1.trans cap.2)) (max_le ac.2 Vc.2)
  have e0 : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le mp) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le mp))))).trans_le (envLower rh mp pm)
  have f : 4≤ref r N q p := by
    have b := add_one_le_exp ((72/100:ℝ)*H N)
    exact (by linarith only [Hn,b] : 4≤exp ((72/100:ℝ)*H N)).trans (floor q p pp cond req)
  have kind := cond.imp_right And.left
  let m := ref r N q p
  let κ := exp ((1/(4*10^9):ℝ)*H N)/m
  have mp' : 0<m := (by norm_num : (0:ℝ)<4).trans_le f
  have k1 : κ≤1 := (div_le_one mp').mpr ((exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (1/(4*10^9):ℝ)≤72/100) (by linarith only [Hn]))).trans
    (floor q p pp cond req))
  have energy := AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh qp mp pm Vc.1
  have e : price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤κ*m^2 := by
    have z := energy.trans (mul_le_mul_of_nonneg_right (poly p) mp'.le)
    exact z.trans_eq (by
      change exp ((1/(4*10^9):ℝ)*H N)*m=(exp ((1/(4*10^9):ℝ)*H N)/m)*m^2
      field_simp [mp'.ne'] <;> ring)
  exact (finite (κ:=κ) kind pc mp e0 k1 f (allow q p qp z.2.1)
    (integ q p y M V ((by decide : 0<32).trans_le mp) pp kind pc sh) e).1

end AuxiliaryActualRationalLaw
#print axioms AuxiliaryActualRationalLaw.actual

#print axioms AuxiliaryActualRationalLaw.overReference
