module

public import MainWeightedGlobalMean

@[expose] public section

/-! Astra 6.2. Deterministic reference and weight prices for the complete
dyadic parent octaves of the original internal main box. -/
noncomputable section
namespace MainNativeBandCalibration

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest FixedContentBand
open FifthOwnRationalPopulation (workScale)
open scoped Classical Topology BigOperators

set_option maxHeartbeats 6800000
set_option maxRecDepth 12000

def anchor (N e q : ℕ) : ℝ :=
  let V := internalWidth N e
  ShortScorePhysicalWidth.outer N q (M N*V) V 0

def reference (N e q : ℕ) (θ : ℝ) : ℝ :=
  FixedContentBand.dens (next N e θ) ⌊anchor N e q⌋₊ 1

def population (N e q : ℕ) : ℝ :=
  childReference q (y N) (M N) (internalWidth N e)

def ownReference (N e p : ℕ) (θ : ℝ) : ℝ :=
  population N e p*reference N e p θ

def parentBand (k : ℕ) : Finset ℕ := CompleteBandMoment.band (2^k)

def valid (N e : ℕ) (θ : ℝ) : Finset ℕ := Ico (next N e θ) e

def mode (N e : ℕ) (θ : ℝ) (k : ℕ) : Mode e (next N e θ) 1 zero_lt_one :=
  if hk : k∈valid N e θ then
    .octave (2^k) (fun _ => 1)
      (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).1)
      (by rw [mul_comm,←pow_succ];exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).2)
      (fun _ _ => ⟨le_rfl,le_rfl⟩)
  else .ordinary

def weight (N e : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  (insert 0 ((parentBand k).image (fun p : ℕ => 1/((p:ℝ)*ownReference N e p θ)))).max'
    (insert_nonempty _ _)

theorem weightNonneg (N e : ℕ) (θ : ℝ) (k : ℕ) : 0≤weight N e θ k :=
  le_max' _ _ (mem_insert_self _ _)

theorem weightDominates (N e : ℕ) (θ : ℝ) (k p : ℕ) (hp : p∈parentBand k) :
    1/((p:ℝ)*ownReference N e p θ)≤weight N e θ k := by
  let f := fun l : ℕ => 1/((l:ℝ)*ownReference N e l θ)
  have member : f p∈(parentBand k).image f := mem_image_of_mem f hp
  unfold weight
  exact le_max' (insert 0 ((parentBand k).image f)) (f p) (mem_insert_of_mem member)

private theorem anchorMul (N e q : ℕ) :
    anchor N e q=anchor N e 1/(q:ℝ) := by
  simp only [anchor,ShortScorePhysicalWidth.outer,Nat.cast_one,div_one]

private theorem psiMono (y : ℕ) : Monotone (SmoothRatios.Ψ y) := by
  intro a b ab
  unfold SmoothRatios.Ψ
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,sm⟩ := Nat.mem_smoothNumbersUpTo.mp hn
  exact Nat.mem_smoothNumbersUpTo.mpr ⟨hi.trans (Nat.floor_mono ab),sm⟩

private theorem densityIncrease (e x x' p p' : ℕ) (C : ℝ) (pr : 0<p) (pr' : 0<p')
    (xp : 0<x) (xp' : 0<x') (lo : (x:ℝ)/p≤(x':ℝ)/p') (hi : (x':ℝ)/p'≤C*((x:ℝ)/p)) :
    FixedContentBand.dens e x p≤C*FixedContentBand.dens e x' p' := by
  let v : ℝ := (x:ℝ)/p
  let w : ℝ := (x':ℝ)/p'
  have vp : 0<v := div_pos (Nat.cast_pos.mpr xp) (Nat.cast_pos.mpr pr)
  have wp : 0<w := div_pos (Nat.cast_pos.mpr xp') (Nat.cast_pos.mpr pr')
  change SmoothRatios.Ψ (2^e) v/v≤C*(SmoothRatios.Ψ (2^e) w/w)
  apply (div_le_iff₀ vp).mpr
  calc
    _ ≤ SmoothRatios.Ψ (2^e) w := psiMono _ lo
    _ = (SmoothRatios.Ψ (2^e) w/w)*w := (div_mul_cancel₀ _ wp.ne').symm
    _ ≤ (SmoothRatios.Ψ (2^e) w/w)*(C*v) := mul_le_mul_of_nonneg_left hi
      (div_nonneg (Nat.cast_nonneg _) wp.le)
    _ = _ := by ring

private theorem floorReference (e l : ℕ) (X : ℝ) (xp : 0<⌊X/(l:ℝ)⌋₊) :
    FixedContentBand.dens e ⌊X⌋₊ l≤FixedContentBand.dens e ⌊X/(l:ℝ)⌋₊ 1 := by
  let a : ℝ := (⌊X⌋₊:ℕ)/(l:ℝ)
  let z := ⌊X/(l:ℝ)⌋₊
  have zz : ⌊a⌋₊=z := by
    dsimp only [a,z]
    rw [Nat.floor_div_eq_div,Nat.floor_div_natCast]
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr xp
  have za : (z:ℝ)≤a := zz ▸ Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold FixedContentBand.dens PhysicalSmoothProjection.density
  simp only [Nat.cast_one,div_one]
  change SmoothRatios.Ψ (2^e) a/a≤SmoothRatios.Ψ (2^e) (z:ℝ)/(z:ℝ)
  have P : SmoothRatios.Ψ (2^e) a=SmoothRatios.Ψ (2^e) (z:ℝ) := by
    simp only [SmoothRatios.Ψ,zz,Nat.floor_natCast]
  rw [P]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) zr za

/-- The same-box ratio from an actual divided octave component to
the ordinary density at another parent in that octave. -/
theorem dividedRatio (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ e q p l : ℕ,∀ θ : ℝ,
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      4≤q → q≤2^next N e θ → 2≤p → p≤2^e → 2≤l → l≤2^e →
      p≤2*l → l≤2*p →
      FixedContentBand.dens (next N e θ) ⌊anchor N e q⌋₊ p≤(D N)^(130:ℝ)*reference N e l θ := by
  obtain ⟨v,radial⟩ := RadialReferenceCharge.scalar rh
  filter_upwards [radialAt rh 1 v (by norm_num),dividedAnchors rh 0 (by norm_num),outerRange,
    FifthIncomingPooledBudget.parentDenominatorLower rh,
    FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,IntegerInputScales.geometry,
    Dtop.eventually_ge_atTop (max 4 (exp 4))] with N radialAt near outer lot bits geo scale
  intro e q p l θ elo ehi θp θcap across q4 qY p2 ph l2 lh pl lp
  let V := internalWidth N e
  let h := M N*V
  let Y : ℕ := 2^next N e θ
  let X := anchor N e 1
  let Xq := anchor N e q
  let z := ⌊Xq⌋₊
  let x := 2*z
  have q0 : 0<q := (by decide : 0<4).trans_le q4
  have q2 : (2:ℝ)≤q := Nat.cast_le.mpr ((by decide : 2≤4).trans q4)
  have p0 : 0<p := (by decide : 0<2).trans_le p2
  have l0 : 0<l := (by decide : 0<2).trans_le l2
  have V0 : 0<V := Nat.pow_pos (by decide)
  have h0 : 0<h := Nat.mul_pos ((by decide : 0<32).trans_le lot.1) V0
  have bL : (V:ℝ)/2≤V := div_le_self (Nat.cast_nonneg _) (by norm_num)
  have qE := qY.trans (Nat.pow_le_pow_right (by decide : 0<2) across)
  have form : Xq=X/(q:ℝ) := anchorMul N e q
  have atAnchor (q' p' : ℕ) (q'0 : 0<q') (q'E : q'≤2^e) (p'0 : 0<p') (p'E : p'≤2^e) :
      0<⌊anchor N e q'⌋₊ ∧ p'≤⌊anchor N e q'⌋₊ := by
    have X0 : 0≤anchor N e q' :=
      (outer e q' h V θ 0 elo ehi θp θcap across q'0 q'E h0 le_rfl bL le_rfl le_rfl zero_le_one).1.le
    have a := near e q' h V p' θ 0 (anchor N e q') elo ehi θp θcap across
      q'0 q'E h0 le_rfl bL le_rfl le_rfl zero_le_one p'0 p'E
      (by simpa only [rpow_zero,mul_one,anchor,h,V] using div_le_self X0 (by norm_num : (1:ℝ)≤2)) le_rfl
    exact ⟨a.1,a.2.1⟩
  have z2 : 2≤z := p2.trans (atAnchor q p q0 qE p0 ph).2
  have z0 : 0<z := (by decide : 0<2).trans_le z2
  have x0 : 0<x := Nat.mul_pos (by decide) z0
  have xq0 : 0≤Xq := le_of_not_gt (fun n => z0.ne' (Nat.floor_of_nonpos n.le))
  have Xq2 : (2:ℝ)≤Xq := (Nat.cast_le.mpr z2 : (2:ℝ)≤z).trans (Nat.floor_le xq0)
  have oq : (0:ℝ)<q := Nat.cast_pos.mpr q0
  have X0 : 0<X := by
    rw [form] at Xq2
    simpa only [zero_mul] using (lt_div_iff₀ oq).mp ((by norm_num : (0:ℝ)<2).trans_le Xq2)
  have lo : X/(2*(Y:ℝ)^ (1:ℝ))≤(x:ℝ) := by
    rw [rpow_one]
    have first : X/(2*(Y:ℝ))≤Xq := by
      rw [form]
      exact div_le_div_of_nonneg_left X0.le oq (by have z := (Nat.cast_le.mpr qY : (q:ℝ)≤Y);linarith only [z,oq])
    have last : Xq≤(x:ℝ) := by
      have nz := Nat.lt_floor_add_one Xq
      have iz : (2:ℝ)≤z := Nat.cast_le.mpr z2
      change Xq<(z:ℝ)+1 at nz
      simp only [x,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [nz,iz]
    exact first.trans last
  have hi : (x:ℝ)≤X := by
    have zle : (z:ℝ)≤Xq := Nat.floor_le ((by norm_num : (0:ℝ)≤2).trans Xq2)
    have a : 2*Xq≤X := by
      rw [form,←mul_div_assoc]
      apply (div_le_iff₀ oq).mpr
      simpa only [mul_comm X (q:ℝ)] using mul_le_mul_of_nonneg_right q2 X0.le
    simp only [x,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [zle,a]
  have raw := radialAt e 1 h V l x θ 0 elo ehi θp θcap across (by decide)
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))) h0 le_rfl bL le_rfl le_rfl zero_le_one l0 lh lo hi
  have rad := radial (next N e θ) ⌊X⌋₊ x l (32*((1:ℝ)+1)*L N)
    (bits.trans (le_max_left _ _)) raw.1 x0 raw.2
  have zoom : FixedContentBand.dens (next N e θ) z p≤4*FixedContentBand.dens (next N e θ) x l := by
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr p0
    have ll : 0<(l:ℝ) := Nat.cast_pos.mpr l0
    have P : (p:ℝ)≤2*l := by exact_mod_cast pl
    have Q : (l:ℝ)≤2*p := by exact_mod_cast lp
    have zz : 0≤(z:ℝ) := Nat.cast_nonneg _
    apply densityIncrease _ _ _ _ _ _ p0 l0 z0 x0
    · simp only [x,Nat.cast_mul,Nat.cast_ofNat]
      apply (div_le_div_iff₀ pp ll).mpr
      nlinarith only [mul_le_mul_of_nonneg_right Q zz]
    · simp only [x,Nat.cast_mul,Nat.cast_ofNat]
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ ll pp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right P zz]
  have old : FixedContentBand.dens (next N e θ) ⌊X⌋₊ l≤reference N e l θ := by
    have ok := (atAnchor l 1 l0 lh (by decide) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))).1
    rw [reference,anchorMul N e l]
    exact floorReference (next N e θ) l X (by rw [←anchorMul N e l];exact ok)
  have sat : 4*exp (4+32*((1:ℝ)+1)*L N)≤(D N)^(130:ℝ) := by
    have d4 : 4≤D N := (le_max_left _ _).trans scale
    have d0 := zero_lt_one.trans_le geo.1
    have dlog := log_le_log (exp_pos 4) ((le_max_right _ _).trans scale)
    rw [log_exp] at dlog
    have LL : L N≤2*log (D N) := by
      change log (2*D N)≤2*log (D N)
      rw [log_mul (by norm_num) d0.ne']
      linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((by norm_num : (2:ℝ)≤4).trans d4)]
    conv_lhs => arg 1; rw [←exp_log (by norm_num : (0:ℝ)<4)]
    rw [←exp_add,rpow_def_of_pos d0,exp_le_exp]
    linarith only [dlog,LL,log_le_log (by norm_num : (0:ℝ)<4) d4]
  have target0 : 0≤reference N e l θ :=
    refNonneg (.ordinary (e:=next N e θ)) ⌊anchor N e l⌋₊ (M N*V)
  calc
    _ ≤ 4*FixedContentBand.dens (next N e θ) x l := zoom
    _ ≤ 4*(exp (4+32*((1:ℝ)+1)*L N)*FixedContentBand.dens (next N e θ) ⌊X⌋₊ l) :=
      mul_le_mul_of_nonneg_left rad (by norm_num)
    _ ≤ 4*(exp (4+32*((1:ℝ)+1)*L N)*reference N e l θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left old (exp_pos _).le) (by norm_num)
    _ = (4*exp (4+32*((1:ℝ)+1)*L N))*reference N e l θ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right sat target0

/-- Erasing the one modulus on each rational side costs at most half
the population, uniformly on the actual internal boxes. -/
theorem populationRatio (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ e q l : ℕ,baseBits N≤e → e≤firstBits N →
      q.Prime → l.Prime → 2^baseBits N≤l →
      (q:ℝ)*population N e q≤4*(l:ℝ)*population N e l := by
  have eventuallyMany : ∀ᶠ V : ℕ in atTop, (2:ℝ)≤(V:ℝ)/(16*log (V:ℝ)) := by
    have natTop : Tendsto (fun V : ℕ => (V:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have large := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp natTop)
    filter_upwards [large.eventually_ge_atTop 32,eventually_ge_atTop (2:ℕ)] with V large V2
    have vp : (0:ℝ)<V := Nat.cast_pos.mpr ((by decide : 0<2).trans_le V2)
    change 32≤exp (log (V:ℝ))/(log (V:ℝ))^1 at large
    rw [exp_log vp,pow_one] at large
    have lp : 0<log (V:ℝ) := log_pos (Nat.one_lt_cast.mpr ((by decide : 1<2).trans_le V2))
    apply (le_div_iff₀ (mul_pos (by norm_num) lp)).mpr
    linarith only [(le_div_iff₀ lp).mp large]
  obtain ⟨v₀,large⟩ := eventually_atTop.mp eventuallyMany
  filter_upwards [afterDeletion rh,denominators rh,baseTop.eventually_ge_atTop (max v₀ 32),
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N num den base M32
  intro e q l elo ehi qp lp lbound
  let V := internalWidth N e
  let W := M N
  let A := fun d => ((childNumerators d (y N) W V).card:ℝ)
  let B₀ := fun d => ((childDenominatorsAt d V).card:ℝ)
  let A₀ := (FifthOwnRationalPopulation.nums (y N) W V 1).card
  let B₁ := (FifthOwnRationalPopulation.dens V).card
  obtain ⟨Vlo,Vhi⟩ := widthRange elo ehi
  have big := base.trans Vlo
  have numq : A q≤(A₀:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    simp only [childNumerators,SmoothDenominatorMarginal.numerators,mem_filter] at hn
    simp only [A₀,FifthOwnRationalPopulation.nums,tagNumerators,mul_one,
      SmoothDenominatorMarginal.numerators,mem_filter]
    exact ⟨hn.1,hn.2.1,by simp⟩
  have numl : (A₀:ℝ)/2≤A l := (num V l ((le_max_right _ _).trans big) Vhi lp lbound).1
  have denn (d : ℕ) : B₀ d≤(B₁:ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have atLeastTwo : 2≤B₁ := by
    have paid := (large V ((le_max_left _ _).trans big)).trans ((den V l Vlo lp).trans (denn l))
    exact_mod_cast paid
  have denl : (B₁:ℝ)/2≤B₀ l := FifthActiveRational.denominatorHalf lp atLeastTwo
  have prod : A q*B₀ q≤(2*A l)*(2*B₀ l) := mul_le_mul
    (numq.trans (by linarith only [numl])) ((denn q).trans (by linarith only [denl]))
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have Wp : 0<(W:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32.1)
  have form (q : ℕ) (hq : q.Prime) : (q:ℝ)*population N e q=(A q*B₀ q)/(W:ℝ) := by
    change (q:ℝ)*(A q*B₀ q/(q*(W:ℝ)))=_
    field_simp [(Nat.cast_pos.mpr hq.pos : (0:ℝ)<q).ne',Wp.ne']
  rw [mul_assoc,form q qp,form l lp]
  exact (div_le_div_of_nonneg_right prod Wp.le).trans_eq (by ring)

/-- Comparison to a fixed legal physical site controls the exact
envelope including its inserted floor. -/
theorem anchorEnvelope (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (e q : ℕ) [NeZero q],∀ θ : ℝ,∀ o : Mode e (next N e θ) ω ω0,
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      0<q → q≤2^e → 0<ShortScorePhysicalWidth.sigma N →
      let V := internalWidth N e
      let d := ref o.ask ⌊anchor N e q⌋₊ (M N*V)
      exp (-(968/1000:ℝ)*H N)≤d ∧ envelope N q V o.ask≤AuxiliaryOuterBand.factor ω*d ∧
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,∀v∈childBox q (y N) (M N) V Q r s,
        d≤AuxiliaryOuterBand.factor ω*density N q Q r o.ask v := by
  filter_upwards [MainOuterReferences.original rh grh ω ω0,outerReference rh grh ω ω0,
    OriginalMainPhysicalVolume.integerSize,FifthIncomingPooledBudget.parentDenominatorLower rh]
    with N compare lower intSize lot
  intro e q inst θ o elo ehi θp θcap cut qp qE σp V d
  let h := M N*V
  have Vp : 0<V := Nat.pow_pos (by decide)
  have hp : 0<h := Nat.mul_pos ((by decide : 0<32).trans_le lot.1) Vp
  have kV : 1≤2*V^2 := by
    have one := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 Vp.ne')
    omega
  let U : AuxiliaryOuterReferences.Site (M N) V := ⟨h,V,0,hp,
    (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num : (1:ℝ)≤8)).trans_eq
      (Nat.cast_mul _ _).symm, le_rfl,div_le_self (Nat.cast_nonneg _) (by norm_num),le_rfl,le_rfl,zero_le_one⟩
  have hN := (intSize e h 1 θ elo ehi θp θcap cut hp le_rfl (by decide) kV).1
  have floor : exp (-(968/1000:ℝ)*H N)≤d :=
    (lower e q U.h U.b θ U.t o elo ehi θp θcap cut qp qE U.pos U.high hN U.left U.right U.t0 U.t1).2.1
  have C1 : 1≤AuxiliaryOuterBand.factor ω := (one_le_exp (by norm_num)).trans (le_max_left _ _)
  refine ⟨floor,?_,?_⟩
  · apply MainEnvelopeAtPoint.cap N q V o.ask
    · exact floor.trans (le_mul_of_one_le_left ((exp_pos _).le.trans floor) C1)
    · intro Q hQ r hr s v hv
      have vd : FifthChildAlgebra.PointData q (y N) (M N) V Q r s v := by
        with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
      simpa only [MainOuterReferences.radius,AuxiliaryEnvelopeAtPoint.site,
        OriginalMainLocalCount.density,FifthChildPairAtSearch.radius,U,d,h,anchor,V] using
        compare e q θ U (AuxiliaryEnvelopeAtPoint.site vd) o elo ehi θp θcap cut qp qE hN σp
  · intro Q hQ r hr s v hv
    have vd : FifthChildAlgebra.PointData q (y N) (M N) V Q r s v := by
      with_reducible exact @FifthChildAlgebra.pointData q (y N) (M N) V Q r s hQ hr v hv
    let w := AuxiliaryEnvelopeAtPoint.site vd
    have wn := (intSize e w.h 1 θ elo ehi θp θcap cut w.pos w.high (by decide) kV).1
    simpa only [MainOuterReferences.radius,AuxiliaryEnvelopeAtPoint.site,
      OriginalMainLocalCount.density,FifthChildPairAtSearch.radius,U,w,d,h,anchor,V] using
      compare e q θ w U o elo ehi θp θcap cut qp qE wn σp

private theorem bandsHarmonic (k : ℕ) : (∑p∈parentBand k,1/(p:ℝ))≤1 := by
  let P : ℕ := 2^k
  have Pp : 0<(P:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pbound (p : ℕ) (hp : p∈parentBand k) : P<p ∧ p≤2*P :=
    mem_Ioc.mp (mem_filter.mp hp).1
  have hcard : (parentBand k).card≤P := by
    change ((Ioc P (2*P)).filter Nat.Prime).card≤P
    have size (j : ℕ) : 2*j-j=j := by simp [two_mul]
    exact (card_filter_le _ _).trans ((Nat.card_Ioc P (2*P)).trans_le (size P).le)
  calc
    _ ≤ ∑ _p∈parentBand k,1/(P:ℝ) := sum_le_sum (fun p hp =>
      div_le_div_of_nonneg_left zero_le_one Pp (Nat.cast_le.mpr (pbound p hp).1.le))
    _ = ((parentBand k).card:ℝ)/P := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := (div_le_one Pp).mpr (Nat.cast_le.mpr hcard)

/-- Sum over the actual complete dyadic exponents, using the exact
reference envelopes and maximum reciprocal canonical parent weights. -/
theorem budget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ e q : ℕ,baseBits N≤e → e≤firstBits N →
      (pr : q.Prime) → 2^baseBits N≤q →
      let θ := printedTheta N e
      q≤2^next N e θ → 0<ShortScorePhysicalWidth.sigma N →
      letI : Fact q.Prime := ⟨pr⟩
      ∀ J : Finset ℕ,J⊆valid N e θ →
        (∑k∈J,weight N e θ k*(population N e q*envelope N q (internalWidth N e) (mode N e θ k).ask))≤
          (D N)^(134:ℝ)/(q:ℝ) := by
  let C := AuxiliaryOuterBand.factor 1
  filter_upwards [dividedRatio rh,populationRatio rh,anchorEnvelope rh grh 1 zero_lt_one,
    MainInternalRational.referenceFloor rh,printedStep,baseTop.eventually_ge_atTop 4,
    FifthChildRationalPopulation.childExponent,IntegerInputScales.geometry,
    Dtop.eventually_ge_atTop (max 4 C)] with N divided pop env floor steps base Dchild geo large
  intro e q elo ehi pr qlo θ qY sp J subJ
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let m := population N e q
  let K := (D N)^(130:ℝ)
  have D1 := geo.1
  have Dp := zero_lt_one.trans_le D1
  have C0 : 0≤C := (exp_pos _).le.trans (le_max_left _ _)
  have K0 : 0≤K := rpow_nonneg Dp.le _
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have q4 : 4≤q := base.trans qlo
  obtain ⟨θp,θcap,cut,_⟩ := steps e elo ehi
  have qE := qY.trans (Nat.pow_le_pow_right (by decide : 0<2) cut)
  have mp : 0<m := (exp_pos _).trans_le (floor e q elo ehi pr qlo qE)
  have per (k : ℕ) (hk : k∈J) :
      weight N e θ k*(m*envelope N q V (mode N e θ k).ask)≤4*C*K/(q:ℝ) := by
    let P : ℕ := 2^k
    let o := mode N e θ k
    let b := envelope N q V o.ask
    let A := parentBand k
    have active := subJ hk
    have bound (l : ℕ) (hl : l∈A) : l.Prime ∧ 2^baseBits N≤l ∧ 4≤l ∧ l≤2^e := by
      have sl := (mem_filter.mp hl).1
      have pl : l.Prime := (mem_filter.mp hl).2
      have lo : 2^next N e θ≤l := (Nat.pow_le_pow_right (by decide) (mem_Ico.mp active).1).trans
        (mem_Ioc.mp sl).1.le
      have lo' : 2^baseBits N≤l := (Nat.pow_le_pow_right (by decide)
        (le_max_left _ _ : baseBits N≤next N e θ)).trans lo
      have edge : 2*P≤2^e := by
        rw [mul_comm (2:ℕ) P,←pow_succ]
        exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp active).2
      exact ⟨pl,lo',base.trans lo',(mem_Ioc.mp sl).2.trans edge⟩
    have bandSite :
        ref o.ask ⌊anchor N e q⌋₊ (M N*V)≤
          ∑p∈A,FixedContentBand.dens (next N e θ) ⌊anchor N e q⌋₊ p/(p:ℝ) := by
      dsimp only [o]
      rw [mode,dif_pos active]
      change (∑p∈CompleteBandMoment.allowed P (M N*V),1*FixedContentBand.dens (next N e θ) ⌊anchor N e q⌋₊ p/(p:ℝ))≤_
      simp only [one_mul]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _))
    have envAnchor := (env e q θ o elo ehi θp θcap cut pr.pos qE sp).2.1
    have each (l : ℕ) (hl : l∈A) :
        (1/((l:ℝ)*ownReference N e l θ))*(m*b)≤4*C*K/(q:ℝ) := by
      obtain ⟨prime,lb,l4,le⟩ := bound l hl
      letI : Fact l.Prime := ⟨prime⟩
      let d := reference N e l θ
      have ld : 0<d := (exp_pos _).trans_le
        (env e l θ .ordinary elo ehi θp θcap cut prime.pos le sp).1
      have ml : 0<population N e l := (exp_pos _).trans_le (floor e l elo ehi prime lb le)
      have ln : 0<(l:ℝ) := Nat.cast_pos.mpr prime.pos
      have sum : (∑p∈A,FixedContentBand.dens (next N e θ) ⌊anchor N e q⌋₊ p/(p:ℝ))≤K*d := by
        have price := sum_le_sum (s:=A) (fun p hp => by
          obtain ⟨_,_,p4,pe⟩ := bound p hp
          have pB := mem_Ioc.mp (mem_filter.mp hp).1
          have lB := mem_Ioc.mp (mem_filter.mp hl).1
          have pl : p≤2*l := pB.2.trans (Nat.mul_le_mul_left _ lB.1.le)
          have lp : l≤2*p := lB.2.trans (Nat.mul_le_mul_left _ pB.1.le)
          exact div_le_div_of_nonneg_right (divided e q p l θ elo ehi θp θcap cut q4 qY
            ((by decide : 2≤4).trans p4) pe ((by decide : 2≤4).trans l4) le pl lp) (Nat.cast_nonneg p))
        calc
          _ ≤ ∑p∈A,(K*d)/(p:ℝ) := price
          _ = (K*d)*(∑p∈A,1/(p:ℝ)) := by simp only [mul_sum,mul_one_div]
          _ ≤ _ := mul_le_of_le_one_right (mul_nonneg K0 ld.le) (bandsHarmonic k)
      have eb : b≤C*(K*d) := envAnchor.trans (mul_le_mul_of_nonneg_left (bandSite.trans sum) C0)
      have denom : 0<(l:ℝ)*ownReference N e l θ := mul_pos ln (mul_pos ml ld)
      have compare := pop e q l elo ehi pr prime lb
      apply (le_div_iff₀ q0).mpr
      calc
        _ = (((q:ℝ)*m)*b)/((l:ℝ)*ownReference N e l θ) := by ring
        _ ≤ ((4*(l:ℝ)*population N e l)*(C*(K*d)))/((l:ℝ)*ownReference N e l θ) :=
          div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left eb (mul_nonneg q0.le mp.le)).trans
              (mul_le_mul_of_nonneg_right compare (mul_nonneg C0 (mul_nonneg K0 ld.le)))) denom.le
        _ = _ := by
          change _/(l*(population N e l*d))=_
          field_simp [ln.ne',ml.ne',ld.ne']
    have hw : weight N e θ k∈insert 0 (A.image (fun l : ℕ => 1/((l:ℝ)*ownReference N e l θ))) :=
      max'_mem _ _
    rcases mem_insert.mp hw with zero | hit
    · rw [zero,zero_mul]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) C0) K0) q0.le
    · obtain ⟨l,hl,eq⟩ := mem_image.mp hit
      rw [←eq]
      exact each l hl
  have Wcap : workScale N≤(D N)^2 := by
    have rootOne : 1≤FifthOwnRationalPopulation.rootScale N := one_le_rpow D1 (by norm_num)
    have W0 : 0≤workScale N := by
      change 0≤FifthOwnRationalPopulation.rootScale N*H N
      exact mul_nonneg (zero_le_one.trans rootOne) (mul_nonneg (rpow_nonneg Dp.le _) (zero_le_one.trans geo.2.1))
    have logN := (div_mul_cancel₀ (log (N:ℝ)) (zero_lt_one.trans_le geo.2.1).ne').symm
    change log (N:ℝ)=D N*lam N at logN
    calc
      _ ≤ FifthOwnRationalPopulation.rootScale N*workScale N := le_mul_of_one_le_left W0 rootOne
      _ = log (N:ℝ) := FifthOwnRationalPopulation.rootIdentity D1 geo.2.1
      _ = D N*lam N := logN
      _ ≤ (D N)^2 := (mul_le_mul_of_nonneg_left geo.2.2.2.2 Dp.le).trans_eq (by ring)
  have eCap : (e:ℝ)≤(D N)^2 := by
    have ylog := Dchild.2.1
    rw [childY,Nat.cast_pow,Nat.cast_ofNat,log_pow] at ylog
    have logtwo : (1/2:ℝ)≤log 2 :=
      (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    have f0 : (0:ℝ)≤firstBits N := Nat.cast_nonneg _
    have upper := mul_le_mul_of_nonneg_right logtwo f0
    rw [mul_comm (log 2)] at upper
    have fW : (firstBits N:ℝ)≤workScale N := by linarith only [upper,ylog,f0]
    exact (Nat.cast_le.mpr ehi).trans (fW.trans Wcap)
  have card : (J.card:ℝ)≤(D N)^2 := by
    have c : J.card≤e := (card_le_card subJ).trans ((Nat.card_Ico _ _).trans_le (Nat.sub_le _ _))
    exact (Nat.cast_le.mpr c).trans eCap
  have a := sum_le_sum (s:=J) per
  rw [sum_const,nsmul_eq_mul] at a
  apply a.trans
  have cp : C≤D N := (le_max_right _ _).trans large
  have fp : (4:ℝ)≤D N := (le_max_left _ _).trans large
  have term : 4*C*K/(q:ℝ)≤((D N)^2*K)/(q:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul fp cp C0 Dp.le).trans_eq (by ring)) K0) q0.le
  calc
    _ ≤ (D N)^2*((D N)^2*K/(q:ℝ)) := mul_le_mul card term
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) C0) K0) q0.le) (sq_nonneg _)
    _ = ((D N)^4*K)/(q:ℝ) := by ring
    _ = _ := by
      have h : (D N)^(4:ℝ)=(D N)^4 := by
        rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast]
      rw [←h,show K=(D N)^(130:ℝ) from rfl,←rpow_add Dp]
      norm_num

/-- The actual ordinary parent mean controls the same canonical
reference used in the reciprocal octave weights. -/
theorem parentMean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e p : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
      (pr : p.Prime) → 2^baseBits N≤p → p≤2^e →
      (∀l : ℕ,l.Prime → l≤y N → ¬l∣N) →
      let θ := printedTheta N e
      ∀ A : BaseFamily N n,∀ (sp : 0<ShortScorePhysicalWidth.sigma N),
      letI : Fact p.Prime := ⟨pr⟩
      let V := internalWidth N e
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod p,admissible p Q r s →
      ¬deficient p (y N) (M N) V Q r s →
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s
      let o : Mode e (next N e θ) 1 zero_lt_one := .ordinary
      let Z := MainOriginalFibreMoment.hits (e:=e) (q:=p) N θ A o.ask Q r s
      let C := AuxiliaryOuterBand.factor 1
      let α := OriginalMainScalarObservation.scalarConstant (1/512)
      (α/(2*C))*ownReference N e p θ≤OriginalSignedRootTape.finiteMean N.size
        (ShortScorePhysicalWidth.sigma N) R Z := by
  filter_upwards [anchorEnvelope rh grh 1 zero_lt_one,MainModeRealizedMean.original rh grh 1 zero_lt_one,
    printedStep] with N env mean step
  intro n e p deg lo hi pr pLo pHi rough θ A sp V Q hQ r hr s hs good R o Z C α
  letI : Fact p.Prime := ⟨pr⟩
  let S := childBox p (y N) (M N) V Q r s
  let m := population N e p
  let d := reference N e p θ
  let u := ∑v∈S,density N p Q r o.ask v
  have Cpos : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have α0 : 0≤α := div_nonneg (mul_nonneg (exp_pos _).le (by norm_num)) (by norm_num)
  have θs := step e lo hi
  have calibrate := env e p θ o lo hi θs.1 θs.2.1 θs.2.2.1 pr.pos pHi sp
  have lower : m/2≤(S.card:ℝ) := by
    have h : m/2≤(childCount p (y N) (M N) V Q r s:ℝ) :=
      le_of_not_gt (fun z => good ⟨hs,z⟩)
    rwa [childBoxCount hQ hr s hs] at h
  have dp : 0≤d := (exp_pos _).le.trans calibrate.1
  have summed := sum_le_sum (s:=S) (fun v hv => calibrate.2.2 Q hQ r hr s v hv)
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at summed
  change (S.card:ℝ)*d≤C*u at summed
  have price := (mul_le_mul_of_nonneg_right lower dp).trans summed
  have c := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Cpos)).mpr
    (show m*d≤u*(2*C) by linarith only [price])
  have μ := mean n e p deg lo hi pr pLo pHi rough o A Q hQ r hr s hs
  change α*u≤OriginalSignedRootTape.finiteMean N.size (ShortScorePhysicalWidth.sigma N) R Z at μ
  calc
    _ = α*(m*d/(2*C)) := by change (α/(2*C))*(m*d)=_;ring
    _ ≤ α*u := mul_le_mul_of_nonneg_left c α0
    _ ≤ _ := μ

end MainNativeBandCalibration

#print axioms MainNativeBandCalibration.dividedRatio
#print axioms MainNativeBandCalibration.populationRatio
#print axioms MainNativeBandCalibration.anchorEnvelope
#print axioms MainNativeBandCalibration.budget
#print axioms MainNativeBandCalibration.parentMean
