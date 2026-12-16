module

public import AuxiliaryObservedHalfTail

@[expose] public section

/-! Astra 6.2. The same native proxy and residual proof pays the
true one-third tail. This margin permits a later dependent setup guard. -/
noncomputable section
namespace NativeAuxiliaryThirdTail
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open AuxiliaryCompletedLaw (expectation observed)
open AuxiliaryPrintedNativeMoments (hits weight)
open OriginalMainProxyConcentration (order error)
open AuxiliaryCompletedLaw
open scoped Classical BigOperators Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 6500000


def failThird (μ z : ℝ) : ℝ := if μ/3 < |z-μ| then 1 else 0
theorem centered {n q Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (jp : 0<N.size) (mp : 0<mass (Q:=Q) (r:=r) N f s) (S : ℝ) (Sp : 0<S)
    (Z A F : Option (Fin (n+2)→ℤ)→ℝ) (decomp : ∀a,Z a=A a+F a) (k : ℕ) (K' : ℝ)
    (proxyOne : expectation (Q:=Q) (r:=r) N f s (fun a => |A a/S-1|)≤1/64)
    (proxyHigh : expectation (Q:=Q) (r:=r) N f s (fun a => |A a/S-1|^k)≤K') :
    let expect := expectation (Q:=Q) (r:=r) N f s
    let μ := expect Z
    expect (fun a => failThird μ (Z a))≤1024*expect (fun a => (F a/S)^2)+8^k*K' := by
  intro expect μ
  let K := expect (fun a => (F a/S)^2)
  by_cases Ksmall : K≤1/1024
  swap
  · have unit (a : Option (Fin (n+2)→ℤ)) : failThird μ (Z a)≤1 := by
      unfold failThird
      split <;> norm_num
    have prob := mono (Q:=Q) (r:=r) jp f s mp unit
    rw [constant] at prob
    have Kp : 0≤expect (fun a=>|A a/S-1|^k) := by
      have z := mono (Q:=Q) (r:=r) jp f s mp (fun a=>pow_nonneg (abs_nonneg (A a/S-1)) k)
      rw [constant] at z
      exact z
    exact prob.trans (by
      have p := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤8) k) (Kp.trans proxyHigh)
      change _≤1024*K+_
      linarith only [le_of_not_ge Ksmall,p])
  have res2 : expect (fun a => (F a/S)^2)≤K := le_rfl
  have K0 : 0≤K := by
    have hh := mono (Q:=Q) (r:=r) jp f s mp (fun a=>sq_nonneg (F a/S))
    rw [constant] at hh
    exact hh
  let u := fun a : Option (Fin (n+2)→ℤ) => Z a/S-1
  let b := fun a : Option (Fin (n+2)→ℤ) => |F a/S|
  let c := fun a : Option (Fin (n+2)→ℤ) => |A a/S-1|
  have eq : expect u=μ/S-1 := by
    have f : u=(fun a => (1/S)*Z a+(-1)) := by funext a;dsimp only [u];ring
    dsimp only [expect]
    rw [f,add,constant,AuxiliaryCompletedLaw.scale]
    change (1/S)*μ+(-1)=μ/S-1
    ring
  have tr (a : Option (Fin (n+2)→ℤ)) : |u a|≤b a+c a := by
    have p : u a=F a/S+(A a/S-1) := by dsimp only [u];rw [decomp];ring
    rw [p]
    exact abs_add_le _ _
  have absB : expect b≤1/64+16*K := by
    have per (a : Option (Fin (n+2)→ℤ)) : b a≤1/64+16*(F a/S)^2 := by
      have sq := sq_nonneg (4*b a-1/8)
      have e : (b a)^2=(F a/S)^2 := sq_abs _
      nlinarith only [sq,e]
    have m := mono (Q:=Q) (r:=r) jp f s mp per
    rw [add,constant,AuxiliaryCompletedLaw.scale] at m
    exact m.trans (add_le_add_right (mul_le_mul_of_nonneg_left res2 (by norm_num)) _)
  have absU : expect (fun a => |u a|)≤1/16 := by
    have α := mono (Q:=Q) (r:=r) jp f s mp tr
    rw [add] at α
    change expect c≤1/64 at proxyOne
    linarith only [α,absB,proxyOne,Ksmall]
  have center : |μ/S-1|≤1/16 := by
    have l := mono (Q:=Q) (r:=r) jp f s mp (fun a => le_abs_self (u a))
    have r := mono (Q:=Q) (r:=r) jp f s mp (g:=fun a => (-1:ℝ)*u a) (g' :=fun a => |u a|)
      (fun a => by simpa only [neg_one_mul] using (neg_le_abs (u a)))
    rw [AuxiliaryCompletedLaw.scale] at r
    change (-1:ℝ)*expect u≤_ at r
    rw [eq] at r
    change expect u≤_ at l
    rw [eq] at l
    exact abs_le.mpr (by constructor <;> linarith only [l,r,absU])
  have μlow : (15/16:ℝ)≤μ/S := by
    have z := (abs_le.mp center).1
    linarith only [z]
  have bad (a : Option (Fin (n+2)→ℤ)) : failThird μ (Z a)≤64*(F a/S)^2+(8:ℝ)^k*|A a/S-1|^k := by
    by_cases hit : μ/3 < |Z a-μ|
    · rw [failThird,if_pos hit]
      by_cases bf : (1/8:ℝ)<b a
      · have q := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) bf.le 2
        change (1/8:ℝ)^2≤|F a/S|^2 at q
        rw [sq_abs] at q
        have pos : 0≤(8:ℝ)^k*|A a/S-1|^k := by positivity
        nlinarith only [q,pos]
      · have ac : (1/8:ℝ)<c a := by
          by_contra! h
          have t : |Z a/S-μ/S|≤5/16 := by
            have p := abs_sub_le (Z a/S) 1 (μ/S)
            rw [abs_sub_comm 1 (μ/S)] at p
            have w := tr a
            change |Z a/S-1|≤b a+c a at w
            linarith only [p,w,center,h,le_of_not_gt bf]
          have z : μ/S/3 < |Z a/S-μ/S| := by
            rw [←sub_div,abs_div,abs_of_pos Sp,div_right_comm]
            exact div_lt_div_of_pos_right hit Sp
          linarith only [t,z,μlow]
        have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) ac.le k)
          (pow_nonneg (by norm_num : (0:ℝ)≤8) k)
        rw [←mul_pow,show (8:ℝ)*(1/8)=1 by norm_num,one_pow] at p
        exact p.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)))
    · rw [failThird,if_neg hit]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (abs_nonneg _) _))
  have e := mono (Q:=Q) (r:=r) jp f s mp bad
  rw [add,AuxiliaryCompletedLaw.scale,AuxiliaryCompletedLaw.scale] at e
  change _≤1024*K+_
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) K0)
    (mul_le_mul_of_nonneg_left proxyHigh (pow_nonneg (by norm_num) _)))


def indicator {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (Z : (Fin (n+2)→ℤ)→ℝ) :=
  let μ := finite (Q:=Q) (r:=r) N f s Z
  expectation (Q:=Q) (r:=r) N f s (fun x=>failThird μ (observed Z x))


open AuxiliaryObservedHalfTail (proxyPrices)
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    let Z := hits R N p f o.ask
    let W := weight (q:=q) N f
    let w := avg q M W
    let raw := avg q M (fun Q t=>W Q t*indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2))
    raw≤AuxiliaryObservedHalfTail.constant ω*(D N)^(-6*B N) ∧ raw/w≤(D N)^(-3*B N) := by
  filter_upwards [AuxiliaryProxyConcentration.field rh grh row ω ω0,proxyPrices,
    AuxiliaryNormalizedResidual.original rh grh row ω ω0,AuxiliaryPrintedNativeMoments.original rh grh row ω ω0,
    AuxiliaryActualRationalLaw.actual rh grh row,AuxiliaryActualBudget.trueReference rh row,
    OriginalWeightedExcess.exponentialReserve 8 0 (71/100) (by norm_num) le_rfl (by norm_num),
    AuxiliaryFiniteTransfer.original row,requestCaps row,(AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually AuxiliaryFieldGeometry.priceSmall,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1,
    Dtop.eventually_ge_atTop (8*AuxiliaryObservedHalfTail.constant ω),geometry]
    with N proxy moments residual global rational refLower exponential tape caps M32 Msmall qmin jp B1 largeD geo
  intro n q p inst deg pp tag pc kind req rough B₂ mon irr bd base o M f Z W w raw
  let V := alphabet d (value R.width) N
  let y := alphabet mainD a N
  let m := AuxiliaryTwentyReferences.ref R N q p
  let P := AuxiliaryTaggedPoints.points q p y M V
  let G := fun Q t=>m/2≤count q p y M V Q t
  let I := AuxiliaryActualRationalLaw.failures q p y M V
  let d₀ := fun Q r v=>AuxiliaryLocalCount.density N q Q r o.ask v
  let h := fun Q r v=>(FifthSourceUnit.step Q r v).natAbs
  let X := fun Q r v=>AuxiliaryPointDensity.radius d N q Q r v
  let F := fun Q r v c=>AuxiliaryOriginalPair.residual N (h Q r v) o.ask
    (X Q r v) (FifthChildPointCase.value q Q r (f Q r) v c)
  let A := fun Q r v c=>AuxiliaryPrintedNativeMoments.proxy N (h Q r v) o.ask
    (X Q r v) (FifthChildPointCase.value q Q r (f Q r) v c)
  let FS := fun Q (t : ℕ×ZMod q) c=>∑v∈P Q t.1 t.2,F Q t.1 v c
  let S := fun Q (t : ℕ×ZMod q)=>∑v∈P Q t.1 t.2,d₀ Q t.1 v
  let U := fun Q (t : ℕ×ZMod q)=>if G Q t then W Q t*
    finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun x=>(FS Q t x)^2)/(S Q t)^2 else 0
  let δ := (D N)^(-6*B N)
  let ρ := (D N)^(-7*B N)
  let C := AuxiliaryOuterBand.factor ω
  let C₂ := 2*(2*C)^2
  let k := order N
  have qp := NeZero.pos q
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have qKind' : q=1 ∨ q.Prime := kind.imp_right And.left
  have dpos := zero_lt_one.trans_le geo.1
  have δ0 : 0≤δ := (rpow_pos_of_pos dpos _).le
  have C0 : 0≤C₂ := mul_nonneg (by norm_num) (sq_nonneg _)
  have mpos : 0<m := (exp_pos _).trans_le (refLower q p pp kind req)
  have env : 0<envSize M := (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (FifthOwnRationalPopulation.envLower rh M32 Msmall)
  have label (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      t.1∈offsets M ∧ (q=1 ∨ admissible q Q t.1 t.2) ∧
      0<mass (Q:=Q) (r:=t.1) N (f Q t.1) t.2 ∧ W Q t≤3 := by
    have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
    have adm : q=1 ∨ admissible q Q t.1 t.2 := by
      rcases qKind' with eq|pr
      · exact Or.inl eq
      · letI : Fact q.Prime := ⟨pr⟩
        exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
    have data := tape n q Q t.1 deg qY qKind (f Q t.1) t.2 adm (fun _=>0) (by simp)
    exact ⟨hr,adm,(div_pos zero_lt_one (mul_pos (by norm_num) qr)).trans_le data.1,data.2.1⟩
  have laww : (1:ℝ)/8≤w := (global n q p deg pp tag pc kind req rough B₂ mon irr bd base o).1
  have wU : w≤3 := (avgMono (fun Q _ t ht=>(label Q t ht).2.2.2)).trans (avgConst (by norm_num) env)
  have Rprice : avg q M U≤ρ*C₂ := by
    have z := residual n q p deg pp tag pc kind req rough B₂ mon irr bd base o
    exact z.trans_eq (by dsimp only [ρ,C₂,C];ring)
  have Rδ : ρ≤δ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])
  have R8 : (D N)^(-8*B N)≤δ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])
  have rat : avg q M I≤16*δ := (rational q p pp pc kind req).1.trans
    (mul_le_mul_of_nonneg_left ((by simpa only [add_zero,neg_mul] using exponential : _≤(D N)^(-8*B N)).trans R8) (by norm_num))
  have k1 : 1≤k := moments.1
  have weighted (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      W Q t*indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2)
        ≤ 1024*U Q t+(2*δ)*W Q t+3*I Q t := by
    obtain ⟨hr,adm,mp,w3⟩ := label Q t ht
    have W0 : 0≤W Q t := mul_nonneg qr.le mp.le
    let Z₀ := Z Q t.1 t.2
    let fa := f Q t.1
    let expect := expectation (Q:=Q) (r:=t.1) N fa t.2
    let μ := expect (observed Z₀)
    have obsMean : μ=finite (Q:=Q) (r:=t.1) N fa t.2 Z₀ :=
      AuxiliaryCompletedLaw.ofZero N fa t.2 (observed Z₀) rfl
    have eq : indicator (Q:=Q) (r:=t.1) N fa t.2 Z₀=expect (fun x=>failThird μ (observed Z₀ x)) := by
      unfold indicator
      rw [←obsMean]
    by_cases enough : G Q t
    · have Sn : (P Q t.1 t.2).Nonempty := by
        apply card_pos.mp
        have n0 : (0:ℝ)<(P Q t.1 t.2).card := (half_pos mpos).trans_le enough
        exact Nat.cast_pos.mp n0
      have i0 : I Q t=0 := by
        dsimp only [I,AuxiliaryActualRationalLaw.failures]
        exact if_neg (not_lt_of_ge enough)
      let A₀ := fun x=>∑v∈P Q t.1 t.2,observed (A Q t.1 v) x
      let F₀ := observed (FS Q t)
      have decomp (x : Option (Fin (n+2)→ℤ)) : observed Z₀ x=A₀ x+F₀ x := by
        cases x
        · simp only [A₀,F₀,observed,Option.elim,sum_const_zero,zero_add]
        · dsimp only [Z₀,Z,hits,observed,Option.elim,A₀,F₀,FS]
          rw [←sum_add_distrib]
          exact sum_congr rfl (fun v _=>by dsimp only [A,F,AuxiliaryPrintedNativeMoments.proxy];ring)
      have p1 := proxy n q p Q t.1 deg pp kind req hQ hr B₂ base t.2 adm o 1 k1 Sn
      have pk := proxy n q p Q t.1 deg pp kind req hQ hr B₂ base t.2 adm o k le_rfl Sn
      have small := p1.2.2
      simp only [pow_one] at small
      have first : expect (fun a=>|A₀ a/S Q t-1|)≤1/64 := small.trans moments.2.1
      have second : expect (fun a=>|A₀ a/S Q t-1|^k)≤3*(error N)^k := pk.2.2
      have chose := centered fa t.2 jp mp (S Q t) pk.2.1
        (observed Z₀) A₀ F₀ decomp k (3*(error N)^k) first second
      have re :
          expect (fun a=>(F₀ a/S Q t)^2)=
            finite (Q:=Q) (r:=t.1) N fa t.2 (fun x=>(FS Q t x)^2)/(S Q t)^2 := by
        dsimp only [expect]
        rw [AuxiliaryCompletedLaw.ofZero N fa t.2 _ (by simp only [F₀,observed,Option.elim,zero_div,zero_pow (by decide : (2:ℕ)≠0)])]
        simp only [F₀,observed,Option.elim,div_pow]
        have eq' : (fun x=>(FS Q t x)^2/(S Q t)^2)=
            (fun x=>((S Q t)^2)⁻¹*(FS Q t x)^2) := by
          funext x
          rw [div_eq_mul_inv,mul_comm]
        rw [eq',AuxiliaryCompletedLaw.finiteScale,div_eq_mul_inv,mul_comm]
      change expect (fun x=>failThird μ (observed Z₀ x))≤
        1024*expect (fun x=>(F₀ x/S Q t)^2)+(8:ℝ)^k*(3*(error N)^k) at chose
      rw [re] at chose
      have each := mul_le_mul_of_nonneg_left (chose.trans (add_le_add_right moments.2.2 _)) W0
      rw [i0,mul_zero,add_zero]
      change W Q t*indicator (Q:=Q) (r:=t.1) N fa t.2 Z₀≤_
      rw [eq]
      exact each.trans_eq (by dsimp only [U];rw [if_pos enough];ring)
    · have i1 : I Q t=1 := by
        dsimp only [I,AuxiliaryActualRationalLaw.failures]
        exact if_pos (lt_of_not_ge enough)
      have unit (x : Option (Fin (n+2)→ℤ)) : failThird μ (observed Z₀ x)≤1 := by
        unfold failThird
        split <;> norm_num
      have ub := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=t.1) jp fa t.2 mp unit
      rw [AuxiliaryCompletedLaw.constant] at ub
      have loss := (mul_le_mul_of_nonneg_left ub W0).trans (by simpa only [mul_one] using w3)
      change W Q t*indicator (Q:=Q) (r:=t.1) N fa t.2 Z₀≤_
      rw [eq]
      apply loss.trans
      rw [i1,mul_one]
      dsimp only [U]
      rw [if_neg enough,mul_zero,zero_add]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) δ0) W0)
  have bound := avgMono weighted
  rw [avgAdd,avgAdd,avgScale,avgScale,avgScale] at bound
  change raw≤1024*avg q M U+(2*δ)*w+3*avg q M I at bound
  have abs : raw≤AuxiliaryObservedHalfTail.constant ω*δ := by
    apply bound.trans
    have r := mul_le_mul_of_nonneg_left (Rprice.trans (mul_le_mul_of_nonneg_right Rδ C0)) (by norm_num : (0:ℝ)≤1024)
    have p := mul_le_mul_of_nonneg_left wU (mul_nonneg (by norm_num : (0:ℝ)≤2) δ0)
    have a := mul_le_mul_of_nonneg_left rat (by norm_num : (0:ℝ)≤3)
    exact (add_le_add (add_le_add r p) a).trans_eq (by dsimp only [AuxiliaryObservedHalfTail.constant,C₂,C];ring)
  have c0 : 0≤AuxiliaryObservedHalfTail.constant ω := add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have wpos : 0<w := (by norm_num : (0:ℝ)<1/8).trans_le laww
  have norm : raw/w≤(8*AuxiliaryObservedHalfTail.constant ω)*δ := by
    apply (div_le_iff₀ wpos).mpr
    apply abs.trans
    have h := mul_le_mul_of_nonneg_left laww (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) c0) δ0)
    linarith only [h]
  have grow : 8*AuxiliaryObservedHalfTail.constant ω≤(D N)^(3*B N) := largeD.trans ((rpow_one _).ge.trans
    (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])))
  refine ⟨abs,norm.trans ((mul_le_mul_of_nonneg_right grow δ0).trans_eq ?_)⟩
  dsimp only [δ]
  rw [←rpow_add dpos]
  congr 1
  ring


end NativeAuxiliaryThirdTail
