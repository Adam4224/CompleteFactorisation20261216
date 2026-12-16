module

public import PrintedMainWeightedEnergy

@[expose] public section

/-! Astra 6.2. Pay the weighted rational projection at the exact
deterministic centre on each displayed internal main level. -/
noncomputable section
namespace PrintedMainPrefixPrice

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational FifthChildRationalPopulation
open FifthOwnRationalPopulation (scaleTop timeTop workTop workScale mainRanges)
open NativeWeightedPooledCentre NativeWeightedRationalPoints PrintedMainWeightedEnergy
open scoped Classical BigOperators Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem deprice {u z x t : ℝ} (xp : 0<x) (tp : 0<t)
    (pay : 16*u*x*t≤z) : u≤t⁻¹*(z*x⁻¹/16) := by
  apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<16) xp) tp)).mp
  calc
    _ = 16*u*x*t := by ring
    _ ≤ z := pay
    _ = _ := by field_simp [xp.ne',tp.ne']

theorem prefixRatio (rh : RiemannHypothesis) {C : ℝ} (_c0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N → q.Prime →
      2^baseBits N≤q → q≤2^e →
    (q:ℝ)*prefixError C q (M N) (internalWidth N e)≤exp (-workScale N/100)*
      (childNumerators q (y N) (M N) (internalWidth N e)).card := by
  let K:=max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [afterDeletion rh,windows,baseTop.eventually_ge_atTop 32,
    FifthIncomingPooledBudget.parentDenominatorLower rh,mainRanges,childExponent,
    scaleTop.eventually_ge_atTop 1000,workTop.eventually_ge_atTop (100*log (32*K)),
    workTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1]
    with N supply win bot many main child xa big W1 H1
  intro e q elo ehi pr lo hi
  let V:=internalWidth N e
  let Z:=(numeratorEnd (M N) V:ℝ)
  let W:=workScale N
  obtain ⟨vl,vu⟩:=widthRange elo ehi
  have v32:=bot.trans vl
  have zp : 0<Z := Nat.cast_pos.mpr (win V v32 vu).positive
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have vz : M N≤numeratorEnd (M N) V := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    (Nat.mul_le_mul_left (M N) ((by decide : 8≤32).trans v32))
  have Mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le many.1)
  have Zlog : W≤log Z := main.2.2.2.2.1.trans (log_le_log Mp (Nat.cast_le.mpr vz))
  have qY : q≤childY N := hi.trans (Nat.pow_le_pow_right (by decide : 0<2) ehi)
  have qlog : log (q:ℝ)≤W/3 := (log_le_log qp (Nat.cast_le.mpr qY)).trans child.2.1
  have HH : 1000*H N≤W := mul_le_mul_of_nonneg_right xa (zero_le_one.trans H1)
  change 1≤W at W1
  change 100*log (32*K)≤W at big
  have cost : log (32*K)+(33/32:ℝ)*log (q:ℝ)+(17/32:ℝ)*log Z+(3/500:ℝ)*H N+W/100≤log Z := by
    linarith only [big,qlog,Zlog,HH,W1]
  have powCost : (32*K)*(q:ℝ)^(33/32:ℝ)*Z^(17/32:ℝ)*exp ((3/500:ℝ)*H N)*exp (W/100)≤Z := by
    have a:=exp_le_exp.mpr cost
    rw [exp_add,exp_add,exp_add,exp_add,exp_log (mul_pos (by norm_num) Kp),exp_log zp] at a
    rw [rpow_def_of_pos qp,rpow_def_of_pos zp]
    simpa only [mul_comm (log (q:ℝ)),mul_comm (log Z)] using a
  have bridge : 16*((q:ℝ)*prefixError C q (M N) V)≤(32*K)*(q:ℝ)^(33/32:ℝ)*Z^(17/32:ℝ) := by
    unfold prefixError
    have eq : (q:ℝ)^(33/32:ℝ)=(q:ℝ)*(q:ℝ)^SmoothPrefixTransfer.loss := by
      rw [show (33/32:ℝ)=1+SmoothPrefixTransfer.loss by norm_num [SmoothPrefixTransfer.loss],rpow_add qp,rpow_one]
    rw [eq,show (1/2:ℝ)+SmoothPrefixTransfer.loss=17/32 by norm_num [SmoothPrefixTransfer.loss]]
    let x := 32*(q:ℝ)*(q:ℝ)^SmoothPrefixTransfer.loss*Z^(17/32:ℝ)
    have x0 : 0≤x := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) qp.le)
      (rpow_nonneg qp.le _)) (rpow_nonneg zp.le _)
    change _≤(32*K)*((q:ℝ)*(q:ℝ)^SmoothPrefixTransfer.loss)*Z^(17/32:ℝ)
    calc
      _ = C*x := by dsimp only [x,Z];ring
      _ ≤ K*x := mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) x0
      _ = _ := by dsimp only [x];ring
  have pay := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bridge (exp_pos _).le) (exp_pos _).le).trans powCost
  have p : (q:ℝ)*prefixError C q (M N) V≤exp (-W/100)*(Z*exp (-(3*H N/500))/16) := by
    let x := exp ((3/500:ℝ)*H N)
    let t := exp (W/100)
    have xp : 0<x := exp_pos _
    have tp : 0<t := exp_pos _
    have e₁ : exp (-W/100)=t⁻¹ := by
      rw [show -W/100=-(W/100) by ring,exp_neg]
    have e₂ : exp (-(3*H N/500))=x⁻¹ := by
      rw [show -(3*H N/500)=-((3/500:ℝ)*H N) by ring,exp_neg]
    rw [e₁,e₂]
    exact deprice xp tp pay
  exact p.trans (mul_le_mul_of_nonneg_left (supply V q v32 vu pr lo).2 (exp_pos _).le)

end PrintedMainPrefixPrice
#print axioms PrintedMainPrefixPrice.prefixRatio
