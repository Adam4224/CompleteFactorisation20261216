module

public import AuxiliaryFieldGeometry

@[expose] public section

/-! Astra 6.2. On the actual auxiliary field the absolute Dirichlet
progression allowance is at most one, for the full two-modulus source. -/
noncomputable section
namespace AuxiliaryFieldAllowance
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTaggedPopulation AuxiliaryFieldGeometry
open scoped Topology Classical
set_option maxHeartbeats 800000

theorem finite {C : ℝ} {q p M V Q : ℕ} (C0 : 0≤C) (mp : 32≤M) (qp : 0<q) (vp : 0<V) (hQ : Q∈fieldPrimes M)
    (cSmall : 8*C≤(M:ℝ)^(1/8:ℝ)) (qSmall : (q:ℝ)≤(M:ℝ)^(1/8:ℝ)) (vSmall : (V:ℝ)≤(M:ℝ)^(1/8:ℝ)) :
    OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1) (keptDen V q p)≤1 := by
  let x : ℝ := M
  let v : ℝ := V
  let z : ℝ := tops M V p
  let U := x^(1/8:ℝ)
  have x1 : 1≤x := by dsimp only [x];exact_mod_cast ((by decide : 1≤32).trans mp)
  have xp := zero_lt_one.trans_le x1
  have qr : 1≤(q:ℝ) := Nat.one_le_cast.mpr qp
  have vr : 1≤v := Nat.one_le_cast.mpr vp
  have u0 : 0≤U := rpow_nonneg xp.le _
  have c : ((keptDen V q p).card:ℝ)≤v := by
    apply Nat.cast_le.mpr
    have a : keptDen V q p⊆Icc 1 V := fun b hb=>by
      have h := mem_of_mem_erase (mem_of_mem_erase hb)
      exact mem_Icc.mpr ⟨(denominatorData h).1.pos,denominatorLe h⟩
    simpa using Finset.card_le_card a
  have add : (1+((V+1:ℕ):ℝ)/q)≤3*v := by
    rw [Nat.cast_add,Nat.cast_one]
    have h := div_le_self (by positivity : (0:ℝ)≤(V:ℝ)+1) qr
    change _≤3*(V:ℝ)
    change 1≤(V:ℝ) at vr
    linarith only [h,vr]
  have sq : sqrt (((keptDen V q p).card:ℝ)*(1+((V+1:ℕ):ℝ)/q))≤2*U := by
    apply le_trans _ (mul_le_mul_of_nonneg_left vSmall (by norm_num : (0:ℝ)≤2))
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have b := mul_le_mul c add (by positivity : (0:ℝ)≤1+((V+1:ℕ):ℝ)/q) (zero_le_one.trans vr)
    nlinarith only [b,sq_nonneg v]
  have prod : z≤x*U := by
    have l : (tops M V p:ℝ)≤(M:ℝ)*V := by exact_mod_cast Nat.div_le_self (M*V) (8*p)
    exact l.trans (mul_le_mul_of_nonneg_left vSmall xp.le)
  have lq := rpow_le_rpow (Nat.cast_nonneg q : (0:ℝ)≤q) qSmall (by norm_num : (0:ℝ)≤1/32)
  have lz := rpow_le_rpow (Nat.cast_nonneg (tops M V p) : (0:ℝ)≤z) prod (by norm_num : (0:ℝ)≤17/32)
  have up := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul lq lz (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg u0 _))
      (mul_nonneg (by norm_num : (0:ℝ)≤2) C0)) sq (sqrt_nonneg _) (by positivity)
  have XU : x*U=x^(9/8:ℝ) := by rw [show (9/8:ℝ)=1+1/8 by norm_num,rpow_add xp,rpow_one]
  have pow : U^(1/32:ℝ)*(x*U)^(17/32:ℝ)*U=x^(186/256:ℝ) := by
    rw [XU]
    dsimp only [U]
    rw [←rpow_mul xp.le,←rpow_mul xp.le,←rpow_add xp,←rpow_add xp];norm_num
  have pay : 8*C*(U^(1/32:ℝ)*(x*U)^(17/32:ℝ)*U)≤x := by
    rw [pow]
    apply (mul_le_mul_of_nonneg_right cSmall (rpow_nonneg xp.le _)).trans
    change x^(1/8:ℝ)*x^(186/256:ℝ)≤x
    rw [←rpow_add xp]
    exact (rpow_le_rpow_of_exponent_le x1 (by norm_num : (1/8:ℝ)+186/256≤1)).trans_eq (rpow_one x)
  have Qt : (M:ℝ)≤2*(Q.totient:ℝ) := by
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    have gap := (fieldPrimeData hQ).2.1
    exact_mod_cast (show M≤2*(Q-1) by omega)
  have Qt0 : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
  unfold OriginalSmoothRationalGrid.allowance SmoothPrefixTransfer.loss
  norm_num only [show (1/2:ℝ)+1/32=17/32 by norm_num]
  apply (div_le_one Qt0).mpr
  change 2*(C*(q:ℝ)^(1/32:ℝ))*z^(17/32:ℝ)*_≤_
  nlinarith only [up,pay,Qt]

theorem actual {r : Row} (hr : r∈table) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → q≤alphabet mainD 2048 N → ∀Q∈fieldPrimes (height d N),
    OriginalSmoothRationalGrid.allowance C Q q (tops (height d N) (alphabet d (value r.width) N) p)
      (alphabet d (value r.width) N+1) (keptDen (alphabet d (value r.width) N) q p)≤1 := by
  have m := heightTop d constants.1
  have up := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp (tendsto_natCast_atTop_atTop.comp m)
  filter_upwards [m.eventually_ge_atTop 32,up.eventually_ge_atTop (8*C),
    alphabetPower d mainD 2048 (1/8) constants.1 constants.2.2.1 (by norm_num) (by norm_num),
    alphabetPower d d (value r.width) (1/8) constants.1 constants.1 (realRow hr).1 (by norm_num)] with N mp cost qcap vcap
  intro q p qp qhi Q hQ
  exact finite C0 mp qp (Nat.pow_pos (by decide)) hQ cost ((Nat.cast_le.mpr qhi).trans qcap) vcap

end AuxiliaryFieldAllowance
#print axioms AuxiliaryFieldAllowance.actual
