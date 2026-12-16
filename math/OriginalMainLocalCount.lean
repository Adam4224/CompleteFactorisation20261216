module

public import OriginalMainNearTape
public import Mathlib.Data.Nat.Size
public import OriginalMainProxyCap
public import OriginalMainWeightedAggregate

@[expose] public section

/-! Astra 6.2. Fixed polynomial costs on the native main-field tape. -/
noncomputable section
namespace OriginalMainLocalCount

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalMainRootedResidual
open PhysicalPointTest FifthChildRationalGrid FifthChildAlgebra
open scoped Topology Classical BigOperators
set_option maxRecDepth 12500
set_option maxHeartbeats 3100000

theorem scalarPrices : ∀ᶠ N : ℕ in atTop,
    let P := (D N)^(300000:ℝ)
    let R := (N.size:ℝ)
    let U := (2*R+3)*(5*P+1)+1
    8*(U^2+2)+1≤(D N)^(600010:ℝ) ∧
    8*(U*(2*R+3)+2)+1≤(D N)^(300010:ℝ) ∧
    ∀h : ℕ,h≤N → 2*(h.size:ℝ)*exp (4+32*257*L N)≤(D N)^(17000:ℝ) := by
  filter_upwards [geometry,Dtop.eventually_ge_atTop (max 10000 (exp 4)),eventually_gt_atTop (0:ℕ)] with N g big np
  intro P R U
  let d := D N
  let V := d^(3:ℝ)
  have Dp := zero_lt_one.trans_le g.1
  have dLarge : 10000≤d := (le_max_left _ _).trans big
  have d3 := (by norm_num : (3:ℝ)≤10000).trans dLarge
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have e := mul_le_mul_of_nonneg_left g.2.2.2.2 Dp.le
  have R0 : 0≤R := Nat.cast_nonneg _
  have Rmax : R≤V := by
    have size := logSize np
    have q := mul_le_mul_of_nonneg_right d3 (sq_nonneg d)
    change (N.size:ℝ)≤d^(3:ℝ)
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
    nlinarith only [size,logN,e,q,g.1,sq_nonneg (d-1)]
  have V1 : 1≤V := one_le_rpow g.1 (by norm_num)
  have V0 := zero_le_one.trans V1
  have P1 : 1≤P := one_le_rpow g.1 (by norm_num)
  have P0 := zero_le_one.trans P1
  have q1 : 1≤V*P := one_le_mul_of_one_le_of_one_le V1 P1
  have q0 := zero_le_one.trans q1
  have a : 2*R+3≤5*V := by linarith only [Rmax,V1]
  have a0 : 0≤2*R+3 := by linarith only [R0]
  have c : 5*P+1≤6*P := by linarith only [P1]
  have c0 : 0≤5*P+1 := by linarith only [P0]
  have z : U≤31*(V*P) := by
    change (2*R+3)*(5*P+1)+1≤31*(V*P)
    nlinarith only [mul_le_mul a c c0 (mul_nonneg (by norm_num) V0),q1]
  have z0 : 0≤U := add_nonneg (mul_nonneg a0 c0) zero_le_one
  have p₂ : 8*(U^2+2)+1≤d*((V*P)^2) := by
    have p := pow_le_pow_left₀ z0 z 2
    have k := mul_le_mul_of_nonneg_right dLarge (sq_nonneg (V*P))
    nlinarith only [p,k,one_le_pow₀ (n := 2) q1]
  have p₁ : 8*(U*(2*R+3)+2)+1≤d*(V*(V*P)) := by
    have p := mul_le_mul z a a0 (mul_nonneg (by norm_num) q0)
    have k := mul_le_mul_of_nonneg_right dLarge (mul_nonneg V0 q0)
    nlinarith only [p,k,one_le_mul_of_one_le_of_one_le V1 q1]
  have eq₂ : d*((V*P)^2)=d^(600007:ℝ) := by
    dsimp only [V,P]
    rw [←rpow_add Dp,pow_two,←rpow_add Dp]
    have t := (rpow_add Dp 1 ((3:ℝ)+300000+(3+300000))).symm
    rw [rpow_one] at t
    exact t.trans (by dsimp only [d]; norm_num)
  have eq₁ : d*(V*(V*P))=d^(300007:ℝ) := by
    dsimp only [V,P]
    rw [←rpow_add Dp,←rpow_add Dp]
    have t := (rpow_add Dp 1 ((3:ℝ)+(3+300000))).symm
    rw [rpow_one] at t
    exact t.trans (by dsimp only [d]; norm_num)
  refine ⟨(p₂.trans_eq eq₂).trans (rpow_le_rpow_of_exponent_le g.1 (by norm_num)),
    (p₁.trans_eq eq₁).trans (rpow_le_rpow_of_exponent_le g.1 (by norm_num)),?_⟩
  intro h hN
  have bits : (h.size:ℝ)≤V := (Nat.cast_le.mpr (Nat.size_le_size hN)).trans Rmax
  have e4 := log_le_log (exp_pos 4) ((le_max_right _ _).trans big)
  rw [log_exp] at e4
  have LL : L N≤2*log d := by
    change log (2*d)≤2*log d
    rw [log_mul (by norm_num) Dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((by norm_num : (2:ℝ)≤3).trans d3)]
  have ex : exp (4+32*257*L N)≤d^(16449:ℝ) := by
    rw [rpow_def_of_pos Dp,exp_le_exp]
    linarith only [LL,e4]
  have g := mul_le_mul (mul_le_mul (show (2:ℝ)≤d by linarith only [d3]) bits
    (Nat.cast_nonneg _) Dp.le) ex (exp_pos _).le (mul_nonneg Dp.le V0)
  have t : d*V*d^(16449:ℝ)=d^(16453:ℝ) := by
    dsimp only [V]
    rw [mul_assoc,←rpow_add Dp]
    have h := (rpow_add Dp 1 ((3:ℝ)+16449)).symm
    rw [rpow_one] at h
    exact h.trans (by dsimp only [d]; norm_num)
  exact (g.trans_eq t).trans (rpow_le_rpow_of_exponent_le (by linarith only [d3]) (by norm_num))


/-- The centered binary-corrected form has been chosen before the slope is drawn. -/
structure FixedBase (N n Q r : ℕ) where
  c : ℕ→ℤ
  b : ℕ→ℤ
  anchor : FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N
  digits : ∀j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2
  bits : ∀j,0≤b j ∧ b j≤1
  evaluation : FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r c b) (r,Q)=N
  binary : Irreducible (FifthWindowCase.baseForm 2 (FifthSourcePairCase.fixed n Q r c b))
  monic : (FifthWindowCase.baseForm 2 (FifthSourcePairCase.fixed n Q r c b)).Monic
  degree : (FifthWindowCase.baseForm 2 (FifthSourcePairCase.fixed n Q r c b)).natDegree=n+2

def FixedBase.form {N n Q r : ℕ} (a : FixedBase N n Q r) := FifthSourcePairCase.fixed n Q r a.c a.b

abbrev BaseFamily (N n : ℕ) := ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),FixedBase N n Q r

def fieldForm {N n : ℕ} (a : BaseFamily N n) (Q r : ℕ) : FieldIncidences.Form (n+2) :=
  if hQ : Q∈fieldPrimes (M N) then
    if hr : r∈offsets (M N) then (a Q hQ r hr).form else 0
  else 0

theorem fieldForm_at {N n Q r : ℕ} (a : BaseFamily N n) (hQ : Q∈fieldPrimes (M N))
    (hr : r∈offsets (M N)) : fieldForm a Q r=(a Q hQ r hr).form := by
  simp only [fieldForm,dif_pos hQ,dif_pos hr]
def density {e : ℕ} (N q Q r : ℕ) (o : Request e) (v : ℕ×ℕ) : ℝ :=
  ref o ⌊FifthChildPairAtSearch.radius N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs

def references {e : ℕ} (N q V : ℕ) [NeZero q] (o : Request e) : Finset ℝ :=
  insert (exp (-(968/1000:ℝ)*H N)) ((fieldPrimes (M N)).biUnion (fun Q =>
    (offsets (M N)).biUnion (fun r => (univ : Finset (ZMod q)).biUnion (fun s =>
      (childBox q (y N) (M N) V Q r s).image (density N q Q r o)))))

def envelope {e : ℕ} (N q V : ℕ) [NeZero q] (o : Request e) : ℝ :=
  (references N q V o).max' (by exact insert_nonempty _ _)

theorem boundEnvelope {e : ℕ} (N q V : ℕ) [NeZero q] (o : Request e) (Q r : ℕ) (s : ZMod q)
    (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) (v : ℕ×ℕ)
    (hv : v∈childBox q (y N) (M N) V Q r s) :
    density N q Q r o v≤envelope N q V o := by
  apply le_max'
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨r,hr,
    mem_biUnion.mpr ⟨s,mem_univ s,mem_image_of_mem _ hv⟩⟩⟩)

theorem floorEnvelope {e : ℕ} (N q V : ℕ) [NeZero q] (o : Request e) :
    exp (-(968/1000:ℝ)*H N)≤envelope N q V o :=
  le_max' _ _ (mem_insert_self _ _)

private theorem meanAdd {d j σ : ℕ} (R : Set (Fin d→ℤ)) (f g : (Fin d→ℤ)→ℝ) :
    OriginalSignedRootTape.finiteMean j σ R (fun a => f a+g a)=
      OriginalSignedRootTape.finiteMean j σ R f+OriginalSignedRootTape.finiteMean j σ R g := by
  have mask : R.indicator (fun a => f a+g a)=(fun a => R.indicator f a+R.indicator g a) := by
    funext a
    by_cases h : a∈R <;> simp [Set.indicator,h]
  unfold OriginalSignedRootTape.finiteMean
  rw [mask]
  change FifthOwnFieldCount.finiteMean σ j d (fun a => R.indicator f a+R.indicator g a)/
    OriginalSignedRootTape.finiteMass j σ R=_
  rw [FifthOwnFieldCount.meanAdd, add_div]
  rfl

set_option maxHeartbeats 15000000 in
/-- Positive and signed price bounds on the original marked affine law, with
one chosen base per field and a deterministic envelope for the exact reference densities. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n e q : ℕ) (θ : ℝ),
    n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    ∀o : Mode e (next N e θ) ω ω0,
    ∀a : BaseFamily N n,
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let b := envelope N q V o.ask
    let σ := ShortScorePhysicalWidth.sigma N
    let E := fun Q r s => FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm a Q r) s
    let F := fun Q r (v : ℕ×ℕ) x => residual N (FifthSourceUnit.step Q r v).natAbs o.ask
      (FifthChildPairAtSearch.radius N q Q r v) (FifthChildPointCase.value q Q r (fieldForm a Q r) v x)
    let Z := fun Q r s x => ∑v∈childBox q (y N) (M N) V Q r s,F Q r v x
    exp ((2/1000:ℝ)*H N)≤m*b ∧
    markedMean q (M N) (fun Q r s => ((q:ℝ)*OriginalSignedRootTape.finiteMass N.size σ (E Q r s))*
      OriginalSignedRootTape.finiteMean N.size σ (E Q r s) (fun x => (Z Q r s x)^2))≤
      3+18*(D N)^(600011:ℝ)*(m*b)+(D N)^(-7*B N)*(m*b)^2 := by
  filter_upwards [scalarPrices, OriginalMainNearTape.transfer,OriginalMainNearTape.original rh grh ω ω0,
    OriginalMainRootedResidual.originalBudget rh grh ω ω0,OriginalMainProxyCap.point rh ω ω0,
    OriginalMainPhysicalVolume.integerSize,MainInternalRational.referenceFloor rh,
    MainInternalRational.baseTop.eventually_ge_atTop 3,OriginalMainWeightedAggregate.originalSquare rh grh
      600011 800001 (by norm_num) (by norm_num),geometry,
    FifthOwnSeparated.coefficientPrices,Dtop.eventually_ge_atTop 2] with
    N prices transfer nearPair farPair scalar intSize refFloor base3 aggregate geo coeff D2
  intro n e q θ deg elo ehi θp θU nextLe pr qL qU rough o a V m b σ E F Z
  letI : Fact q.Prime := ⟨pr⟩
  have σp : 0<σ := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qL)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have Bp := (exp_pos (-(968/1000:ℝ)*H N)).trans_le (floorEnvelope N q V o.ask)
  have lo := mul_le_mul (refFloor e q elo ehi pr qL qU) (floorEnvelope N q V o.ask) (exp_pos _).le
    ((exp_pos _).trans_le (refFloor e q elo ehi pr qL qU)).le
  rw [←exp_add,show (97/100:ℝ)*H N+(-(968/1000:ℝ)*H N)=(2/1000:ℝ)*H N by ring] at lo
  have PointBounds (Q r : ℕ) (s : ZMod q) (hQ : Q∈fieldPrimes (M N))
      (hr : r∈offsets (M N)) (v : ℕ×ℕ) (hv : v∈childBox q (y N) (M N) V Q r s)
      (x : Fin (n+2)→ℤ) :
      let A := (test o.ask).read (FifthChildPointCase.value q Q r (fieldForm a Q r) v x)
      |F Q r v x|≤1 ∧ 0≤A ∧ 0≤A-F Q r v x ∧ A-F Q r v x≤(D N)^(17000:ℝ)*b := by
    let h := (FifthSourceUnit.step Q r v).natAbs
    have pv := FifthChildAlgebra.pointData s hQ hr hv
    have hp : 0<h := Int.natAbs_pos.mpr (stepPositive pv).ne'
    have hV : h≤M N*V := stepBound pv
    have kV : 1≤2*V^2 := by
      have vp : 0<V := (Nat.zero_le _).trans_lt (pv.below.trans_le (denominatorLe pv.denominator))
      have z : 1≤V^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ vp.ne')
      omega
    have hN := (intSize e h 1 θ elo ehi θp θU nextLe hp hV (by decide) kV).1
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip pv
    have bU : v.2≤V := denominatorLe pv.denominator
    let u := FifthChildPointCase.value q Q r (fieldForm a Q r) v x
    have z := scalar e q h v.2 θ ((v.1:ℝ)/v.2) o elo ehi θp θU nextLe pr.pos qU hp hV hN bL bU t0
      (t1.trans (by norm_num)) u
    have P := prices.2.2 h hN
    have d0 : 0≤density N q Q r o.ask v := refNonneg _ _ _
    have lim := (mul_le_mul_of_nonneg_right P d0).trans
      (mul_le_mul_of_nonneg_left (boundEnvelope N q V o.ask Q r s hQ hr v hv)
        (rpow_nonneg (zero_le_one.trans geo.1) _))
    exact ⟨z.1,((test o.ask).unit u).1,z.2.1,z.2.2.trans lim⟩
  have PairBounds (Q r : ℕ) (s : ZMod q) (hQ : Q∈fieldPrimes (M N))
      (hr : r∈offsets (M N)) (hs : admissible q Q r s) (v w : ℕ×ℕ)
      (hv : v∈childBox q (y N) (M N) V Q r s) (hw : w∈childBox q (y N) (M N) V Q r s)
      (ne : v≠w) :
      let A := fun x => (test o.ask).read (FifthChildPointCase.value q Q r (fieldForm a Q r) v x)
      let B := fun x => (test o.ask).read (FifthChildPointCase.value q Q r (fieldForm a Q r) w x)
      OriginalSignedRootTape.finiteMean N.size σ (E Q r s) (fun x => A x*B x)≤(D N)^(600010:ℝ)*b^2 ∧
      OriginalSignedRootTape.finiteMean N.size σ (E Q r s) A≤(D N)^(300010:ℝ)*b := by
    have z := nearPair n e q (y N) Q r θ (a Q hQ r hr).c (a Q hQ r hr).b deg elo ehi θp θU nextLe q2 qU hQ hr
      rough (a Q hQ r hr).anchor (a Q hQ r hr).digits (a Q hQ r hr).bits (a Q hQ r hr).evaluation
      (a Q hQ r hr).binary (a Q hQ r hr).monic (a Q hQ r hr).degree s hs v w hv hw ne o o
    have p : density N q Q r o.ask v≤b := by
      with_reducible exact boundEnvelope N q V o.ask Q r s hQ hr v hv
    have p' : density N q Q r o.ask w≤b := by
      with_reducible exact boundEnvelope N q V o.ask Q r s hQ hr w hw
    have p0 : 0≤density N q Q r o.ask v := refNonneg _ _ _
    have p0' : 0≤density N q Q r o.ask w := refNonneg _ _ _
    have t := mul_le_mul prices.1 (mul_le_mul p p' p0' Bp.le) (mul_nonneg p0 p0')
      (rpow_nonneg (zero_le_one.trans geo.1) _)
    have t' := mul_le_mul prices.2.1 p p0 (rpow_nonneg (zero_le_one.trans geo.1) _)
    intro A B
    dsimp only [E,A,B]
    rw [fieldForm_at a hQ hr]
    refine ⟨(le_abs_self _).trans (z.2.2.2.2.1.trans ?_), (le_abs_self _).trans (z.2.2.2.2.2.trans t')⟩
    simpa only [density,pow_two,mul_assoc] using t
  have Mass (Q r : ℕ) (s : ZMod q) (hs : admissible q Q r s) :
      0<OriginalSignedRootTape.finiteMass N.size σ (E Q r s) ∧
      (q:ℝ)*OriginalSignedRootTape.finiteMass N.size σ (E Q r s)≤3 := by
    have x := transfer n q Q r deg q2 qY (fieldForm a Q r) s hs (fun _ => 0) (by simp)
    exact ⟨(div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le x.1,x.2.1⟩
  have D0 := zero_le_one.trans geo.1
  have powStep : 2*(D N)^(600010:ℝ)≤(D N)^(600011:ℝ) := by
    have z := mul_le_mul_of_nonneg_right D2 (rpow_nonneg D0 (600010:ℝ))
    have id : D N*(D N)^(600010:ℝ)=(D N)^(600011:ℝ) := by
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add (zero_lt_one.trans_le geo.1)]
      norm_num
    exact z.trans_eq id
  have m300 : (D N)^(300010:ℝ)+(D N)^(17000:ℝ)≤(D N)^(600011:ℝ) := by
    have p := rpow_le_rpow_of_exponent_le geo.1 (show (17000:ℝ)≤600010 by norm_num)
    have r := rpow_le_rpow_of_exponent_le geo.1 (show (300010:ℝ)≤600010 by norm_num)
    linarith only [p,r,powStep]
  have m600 : (D N)^(600010:ℝ)+((D N)^(17000:ℝ))^2≤(D N)^(600011:ℝ) := by
    have p : ((D N)^(17000:ℝ))^2≤(D N)^(600010:ℝ) := by
      rw [pow_two,←rpow_add (zero_lt_one.trans_le geo.1)]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [p,powStep]
  refine ⟨lo,?_⟩
  apply aggregate e q N.size σ (n+2) elo ehi pr qL qU σp jp b Bp.le E (fun Q r _ => F Q r)
  · intro Q _ r _ s hs
    exact Mass Q r s hs
  · intro Q hQ r hr s _ v hv x
    exact (PointBounds Q r s hQ hr v hv x).1
  · intro Q hQ r hr s hs many v hv
    let S := childBox q (y N) (M N) V Q r s
    have ne : ∃w∈S,v≠w := by
      by_contra! h
      have sub : S⊆{v} := fun w hw => mem_singleton.mpr (h w hw).symm
      have z := card_le_card sub
      rw [card_singleton] at z
      exact (not_le_of_gt many) z
    obtain ⟨w,hw,ne⟩ := ne
    let A := fun x => (test o.ask).read (FifthChildPointCase.value q Q r (fieldForm a Q r) v x)
    let H := OriginalSignedRootTape.finiteMean N.size σ (E Q r s)
    have p := (PairBounds Q r s hQ hr hs v w hv hw ne).2
    have z : H (fun x => F Q r v x*F Q r v x)≤H (fun x => A x+(D N)^(17000:ℝ)*b) := by
      apply OriginalUniformBandMix.rootMeanMono σp jp _ (Mass Q r s hs).1.le
      intro x
      have ⟨unit,nonnegative,proxy0,cap⟩ := PointBounds Q r s hQ hr v hv x
      have z := mul_le_mul_of_nonneg_right unit (abs_nonneg (F Q r v x))
      rw [←pow_two, sq_abs,one_mul] at z
      have k : |F Q r v x| ≤ A x+(A x-F Q r v x) := by
        apply abs_le.mpr
        change 0≤A x at nonnegative
        change 0≤A x-F Q r v x at proxy0
        constructor <;> linarith only [nonnegative,proxy0]
      change A x-F Q r v x≤_ at cap
      have a := z.trans k
      nlinarith only [a,cap]
    refine z.trans ?_
    dsimp only [H]
    rw [meanAdd,OriginalUniformBandMix.rootMeanConst _ (Mass Q r s hs).1]
    exact (add_le_add_left p _).trans (by
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right m300 Bp.le)
  · intro Q hQ r hr s hs v hv w hw close
    let A := fun v x => (test o.ask).read (FifthChildPointCase.value q Q r (fieldForm a Q r) v x)
    let H := OriginalSignedRootTape.finiteMean N.size σ (E Q r s)
    have p := (PairBounds Q r s hQ hr hs v w hv hw close.1).1
    have z : H (fun x => F Q r v x*F Q r w x)≤
        H (fun x => A v x*A w x+((D N)^(17000:ℝ)*b)^2) := by
      apply OriginalUniformBandMix.rootMeanMono σp jp _ (Mass Q r s hs).1.le
      intro x
      have ⟨_,v0,pv0,pvc⟩ := PointBounds Q r s hQ hr v hv x
      have ⟨_,w0,pw0,pwc⟩ := PointBounds Q r s hQ hr w hw x
      change 0≤A v x at v0
      change 0≤A w x at w0
      change 0≤A v x-F Q r v x at pv0
      change 0≤A w x-F Q r w x at pw0
      change A v x-F Q r v x≤_ at pvc
      change A w x-F Q r w x≤_ at pwc
      have t := mul_le_mul pvc pwc pw0 (mul_nonneg (rpow_nonneg D0 _) Bp.le)
      nlinarith only [t,mul_nonneg v0 pw0,mul_nonneg w0 pv0]
    refine z.trans ?_
    dsimp only [H]
    rw [meanAdd,OriginalUniformBandMix.rootMeanConst _ (Mass Q r s hs).1]
    refine (add_le_add_left p _).trans ?_
    rw [mul_pow,←add_mul]
    exact mul_le_mul_of_nonneg_right m600 (sq_nonneg b)
  · intro Q hQ r hr s hs v hv w hw ne gap
    have z := farPair n e q (y N) Q r θ (a Q hQ r hr).c (a Q hQ r hr).b deg elo ehi θp θU nextLe q2 qU hQ hr
      rough (a Q hQ r hr).anchor (a Q hQ r hr).digits (a Q hQ r hr).bits (a Q hQ r hr).evaluation (a Q hQ r hr).binary
      (a Q hQ r hr).monic (a Q hQ r hr).degree s hs v w hv hw ne gap o o
    change OriginalSignedRootTape.finiteMean N.size σ (E Q r s) _≤_
    dsimp only [E,F]
    rw [fieldForm_at a hQ hr]
    exact (le_abs_self _).trans (z.2.2.2.2.2.2.2.trans (by
      have b1 := boundEnvelope N q V o.ask Q r s hQ hr v hv
      have b2 := boundEnvelope N q V o.ask Q r s hQ hr w hw
      have p := mul_le_mul b1 b2 ((exp_pos _).trans_le z.2.1).le Bp.le
      have eta : 0≤(D N)^(-8*B N+800001)+(D N)^(-8*B N) :=
        add_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (rpow_nonneg (zero_le_one.trans geo.1) _)
      simpa only [density,b,pow_two,mul_comm ((D N)^(-8*B N+800001)+(D N)^(-8*B N))] using
        (mul_le_mul_of_nonneg_right p eta)))

/-- A base family exists for the prescribed fixed binary polynomial. -/
theorem baseFamilyExists {N n : ℕ} (m32 : 32≤M N) (No : Odd N) (deg : n+2=mainDegree N)
    (B : Polynomial (ZMod 2)) (bm : B.Monic) (bi : Irreducible B) (bd : B.natDegree=n+2) :
    Nonempty (BaseFamily N n) := by
  have source (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) :
      Nonempty (FixedBase N n Q r) := by
    have ⟨pr,Qlo,_⟩ := fieldPrimeData hQ
    letI : Fact Q.Prime := ⟨pr⟩
    have Q2 : 2<Q := by omega
    have qo : Odd Q := pr.odd_of_ne_two Q2.ne'
    have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
    obtain ⟨c,b,hc,hd,hb,ha,he⟩ := FifthOwnSeparated.baseForBinary n Q r N rp (offsetLt hQ hr) qo No B bi bd
    refine ⟨⟨c,b,?_,?_,hb,ha,?_,?_,?_⟩⟩
    · rw [←deg]; exact hc
    · rw [←deg]; exact hd
    · rwa [he]
    · rwa [he]
    · rwa [he]
  exact ⟨fun Q hQ r hr => Classical.choice (source Q hQ r hr)⟩

theorem relativeDebt : ∀ᶠ N : ℕ in atTop,∀T : ℝ,exp ((2/1000:ℝ)*H N)≤T →
    3+18*(D N)^(600011:ℝ)*T+(D N)^(-7*B N)*T^2≤2*(D N)^(-7*B N)*T^2 := by
  filter_upwards [OriginalWeightedExcess.exponentialReserve 7 600013 (2/1000)
    (by norm_num) (by norm_num) (by norm_num),Dtop.eventually_ge_atTop 32,geometry] with N debt large geo
  intro T ht
  let P := (D N)^(600011:ℝ)
  let C := (D N)^(600013:ℝ)
  have Dp := zero_lt_one.trans_le geo.1
  have Tp := (exp_pos _).trans_le ht
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg Dp.le _) (zero_le_one.trans geo.2.1)
  have T1 := (one_le_exp (mul_nonneg (by norm_num : (0:ℝ)≤2/1000) H0)).trans ht
  have P1 : 1≤P := one_le_rpow geo.1 (by norm_num)
  have C21 : 21*P≤C := by
    have d : 21≤(D N)^(2:ℝ) := by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,rpow_natCast]
      nlinarith only [large,sq_nonneg (D N-32)]
    exact (mul_le_mul_of_nonneg_right d (zero_le_one.trans P1)).trans_eq (by
      dsimp only [P,C];rw [←rpow_add Dp];norm_num)
  have first : 3+18*P*T≤C*T := by
    have t := mul_le_mul_of_nonneg_right C21 Tp.le
    have z := one_le_mul_of_one_le_of_one_le P1 T1
    nlinarith only [t,z]
  have inv : 1/T≤exp (-(2/1000:ℝ)*H N) := by
    rw [show -(2/1000:ℝ)*H N=-((2/1000:ℝ)*H N) by ring,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ht
  have pay := mul_le_mul_of_nonneg_left (inv.trans debt) (rpow_nonneg Dp.le (600013:ℝ))
  have rate : C*(D N)^(-(7*B N+600013))=(D N)^(-7*B N) := by
    dsimp only [C];rw [←rpow_add Dp];congr 1;ring
  rw [rate] at pay
  have p := mul_le_mul_of_nonneg_right pay (sq_nonneg T)
  have cancel : C*(1/T)*T^2=C*T := by field_simp [Tp.ne'] <;> ring
  rw [cancel] at p
  change 3+18*P*T+(D N)^(-7*B N)*T^2≤2*(D N)^(-7*B N)*T^2
  nlinarith only [first,p]


open OriginalSignedRootTape in
theorem sameTape {d j σ q M : ℕ} [NeZero q]
    (E : ℕ→ℕ→ZMod q→Set (Fin d→ℤ)) (F : ℕ→ℕ→ZMod q→(Fin d→ℤ)→ℝ)
    (positive : ∀Q∈fieldPrimes M,∀r∈offsets M,∀s : ZMod q, admissible q Q r s → 0<finiteMass j σ (E Q r s)) :
    markedMean q M (fun Q r s => (q:ℝ)*finiteMass j σ (E Q r s)*finiteMean j σ (E Q r s) (F Q r s))=
      originalMean M (fun Q r => ∑s : ZMod q,if admissible q Q r s then
        DyadicCoefficientDraw.tape σ j d (DyadicSearchLaw.completed ((E Q r s).indicator (F Q r s))) else 0) := by
  let T := fun Q r s => DyadicCoefficientDraw.tape σ j d
    (DyadicSearchLaw.completed ((E Q r s).indicator (F Q r s)))
  let K := fun Q r => ∑s : ZMod q,if admissible q Q r s then T Q r s else 0
  have sum : originalMean M (fun Q r => ∑s : ZMod q,if admissible q Q r s then
      (q:ℝ)*finiteMass j σ (E Q r s)*finiteMean j σ (E Q r s) (F Q r s) else 0)=
      originalMean M (fun Q r => (q:ℝ)*K Q r) := by
    apply le_antisymm
    all_goals
      apply originalMono
      intro Q hQ r hr
    all_goals
      have eq : (∑s : ZMod q,if admissible q Q r s then
          (q:ℝ)*finiteMass j σ (E Q r s)*finiteMean j σ (E Q r s) (F Q r s) else 0)=(q:ℝ)*K Q r := by
        dsimp only [K]
        rw [mul_sum]
        apply sum_congr rfl
        intro s _
        by_cases hs : admissible q Q r s
        · rw [if_pos hs,if_pos hs,mul_assoc,finiteMean]
          simp only [T]
          field_simp [(positive Q hQ r hr s hs).ne']
        · simp only [if_neg hs,mul_zero]
      first | exact eq.le | exact eq.ge
  unfold markedMean
  rw [sum,originalScale,mul_comm (q:ℝ),mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr (NeZero.ne q)

end OriginalMainLocalCount

#print axioms OriginalMainLocalCount.scalarPrices
#print axioms OriginalMainLocalCount.original

#print axioms OriginalMainLocalCount.baseFamilyExists
#print axioms OriginalMainLocalCount.relativeDebt
#print axioms OriginalMainLocalCount.sameTape
