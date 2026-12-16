module

public import MainInternalRationalOddsScale
public import MainInternalAlgebraicOdds

@[expose] public section

/-! Astra 6.2. Rational survival at the primitive internal congruence box,
relative to its actual lattice-volume scale in both search regimes. -/
noncomputable section
namespace MainInternalRationalOdds
open Finset Real Filter IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational FifthOwnRationalPopulation FifthChildRationalPopulation
open MainInternalRationalOddsScale (ratio)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

theorem numerators (rh : RiemannHypothesis) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ e q : ℕ,baseBits N≤e → e≤firstBits N → q.Prime → 2^baseBits N≤q →
    let v:=internalWidth N e
    let z:=numeratorEnd (M N) v
    (z:ℝ)*exp (-(ratio N e/3+η)*H N)/16≤(childNumerators q (y N) (M N) v).card := by
  obtain ⟨uH,dH⟩ := FifthSharpDensity.fromIndex rh (13159932/10000000000) η (by norm_num) ep
  obtain ⟨uL,dL⟩ := FifthSharpDensity.fromIndex rh (11765814/10000000000) η (by norm_num) ep
  obtain ⟨uI,cut⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [dH,dL,windows,MainInternalRationalOddsScale.actual,afterDeletion rh,
    scaleTop.eventually_ge_atTop (1100*(max uH (max uL uI))),baseTop.eventually_ge_atTop 32] with N high low wins bounds del big bottom
  intro e q lo hi prime qlo v z
  let u:=axis N v
  have vlim:=widthRange lo hi
  have large:=bottom.trans vlim.1
  have w:=wins v large vlim.2
  have ub:=bounds e lo hi
  have lower:=w.lower
  have upper : max uH (max uL uI)≤u := by change rootScale N≤1100*u at lower;linarith only [big,lower]
  have u1 := (le_max_left _ _).trans upper
  have u2 := ((le_max_left _ _).trans (le_max_right _ _)).trans upper
  have u3 := ((le_max_right _ _).trans (le_max_right _ _)).trans upper
  let P:=SmoothRatios.Ψ (y N) (z:ℝ)
  have den : exp (-(ratio N e/3+η)*H N)≤P/z := by
    by_cases hg : MainInternalRationalOddsScale.high N e
    · simp only [ratio,if_pos hg] at ub ⊢
      have a := high u (rationalBits N) u1 ub w.bits w.rangeLow w.rangeHigh
      change _≤SmoothRatios.Ψ (y N) (exp (u*log (y N:ℝ)))/exp (u*log (y N:ℝ)) at a
      rw [←w.identity] at a
      simpa only [neg_mul,P,z] using a
    · simp only [ratio,if_neg hg] at ub ⊢
      have a := low u (rationalBits N) u2 ub w.bits w.rangeLow w.rangeHigh
      change _≤SmoothRatios.Ψ (y N) (exp (u*log (y N:ℝ)))/exp (u*log (y N:ℝ)) at a
      rw [←w.identity] at a
      simpa only [neg_mul,P,z] using a
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr w.positive
  have avail := (le_div_iff₀ zp).mp den
  have shape : tops (M N) v 1=z := by simp [z,numeratorEnd,tops]
  have c := (cut u u3 (rationalBits N) (M N) v 1 w.bits w.rangeLow w.rangeHigh (shape ▸ w.identity)).1
  rw [shape] at c
  have h := (del v q large vlim.2 prime qlo).1
  change P/8≤((nums (y N) (M N) v 1).card:ℝ) at c
  linarith only [avail,c,h]

theorem logCost (η : ℝ) (ep : 0<η) : ∀ᶠ N : ℕ in atTop,∀v : ℕ,2^baseBits N≤v → v≤childV N →
    4096*log (v:ℝ)≤exp (η*H N) := by
  filter_upwards [childExponent,geometry,scaleTop.eventually_ge_atTop (5000/η+2),
    baseTop.eventually_ge_atTop 2,timeTop.eventually_ge_atTop 1,lamTop.eventually_ge_atTop 1] with N child geo aBig bot time lamBig
  intro v lo hi
  have vp : 0<(v:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le (bot.trans lo))
  have vw := log_le_log vp (Nat.cast_le.mpr hi)
  have w0 : 0<workScale N := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _) (zero_lt_one.trans_le time)
  have a1 : 1≤rootScale N := one_le_rpow geo.1 (by norm_num)
  have wN := le_mul_of_one_le_left w0.le a1
  rw [rootIdentity geo.1 geo.2.1] at wN
  have vN : log (v:ℝ)≤log (N:ℝ) := by linarith only [vw,child.2.2.2,child.2.1,wN,w0]
  have nlog : 0<log (N:ℝ) := w0.trans_le wN
  have ap := (div_le_iff₀ ep).mp (show 5000/η≤rootScale N by linarith only [aBig])
  have cost := mul_le_mul_of_nonneg_right ap (zero_le_one.trans geo.2.1)
  have c : log 4096+lam N≤η*H N := by
    change _≤η*(rootScale N*lam N)
    nlinarith only [cost,lamBig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4096)]
  calc
    _ ≤ 4096*log (N:ℝ) := mul_le_mul_of_nonneg_left vN (by norm_num)
    _ = exp (log 4096+lam N) := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<4096),show lam N=log (log (N:ℝ)) from rfl,exp_log nlog]
    _ ≤ _ := exp_le_exp.mpr c

theorem reference (rh : RiemannHypothesis) (η : ℝ) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N → q.Prime → 2^baseBits N≤q →
    let v:=internalWidth N e
    (v:ℝ)^2/q*exp (-(ratio N e/3+η)*H N)≤childReference q (y N) (M N) v := by
  filter_upwards [numerators rh (η/2) (half_pos ep),denominators rh,logCost (η/2) (half_pos ep),
    baseTop.eventually_ge_atTop 32,FifthIncomingPooledBudget.parentDenominatorLower rh] with N num den logs bot mBig
  intro e q lo hi qp qlo v
  let m:=M N
  let z:=numeratorEnd m v
  have ⟨vlow,vup⟩:=widthRange lo hi
  have v32 : 32≤v:=bot.trans vlow
  have v1 : 1<(v:ℝ):=Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have vp:=zero_lt_one.trans v1
  have vl:=log_pos v1
  have mp : 0<(m:ℝ):=Nat.cast_pos.mpr ((by decide : 0<32).trans_le mBig.1)
  have q0 : 0<(q:ℝ):=Nat.cast_pos.mpr qp.pos
  have minX : (m:ℝ)*v/16≤(z:ℝ) := by
    have mv : 16≤m*v := (by decide : 16≤32).trans (mBig.1.trans (Nat.le_mul_of_pos_right _ ((by decide : 0<32).trans_le v32)))
    have t : m*v≤16*z := by dsimp only [z,numeratorEnd];omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by simpa only [mul_comm (z:ℝ) 16] using (by exact_mod_cast t : (m:ℝ)*v≤16*(z:ℝ)))
  let δ:=exp (-(ratio N e/3+η/2)*H N)
  have δp : 0<δ := exp_pos _
  have hlow:= (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right minX δp.le) (by norm_num : (0:ℝ)≤16)).trans (num e q lo hi qp qlo)
  have b:=mul_le_mul hlow (den v q vlow qp) (div_nonneg vp.le (mul_nonneg (by norm_num) vl.le)) (Nat.cast_nonneg _)
  have lower : (v:ℝ)^2/(q:ℝ)*δ/(4096*log (v:ℝ))≤childReference q (y N) m v := by
    apply le_trans _ (div_le_div_of_nonneg_right b (mul_pos q0 mp).le)
    apply le_of_eq
    field_simp [q0.ne',mp.ne',vl.ne'] <;> ring
  apply le_trans _ lower
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4096) vl)).mpr
  have price:=mul_le_mul_of_nonneg_left (logs v vlow vup)
    (mul_nonneg (div_nonneg (sq_nonneg (v:ℝ)) q0.le) (exp_pos (-(ratio N e/3+η)*H N)).le)
  apply price.trans_eq
  rw [mul_assoc,←exp_add,show -(ratio N e/3+η)*H N+η/2*H N=-(ratio N e/3+η/2)*H N by ring]

end MainInternalRationalOdds
#print axioms MainInternalRationalOdds.reference
