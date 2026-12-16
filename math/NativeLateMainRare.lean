module

public import NativeLateMainDeficiency
public import NativeLateMainJointLaw
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The originally marked rare late-main fibres, with the
actual denominator factor branch and retained setup law. -/
noncomputable section
namespace NativeLateMainRare
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthOwnRationalPopulation (workScale workTop scaleTop timeTop mainRanges)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainRootTape (originalSampler)
open FifthIncomingPublic (markedMean BaseFamily)
open PhysicalAcceptedMoments (accept)
open MainPrivateGenusLimit (Rough)
open FiniteExpectation OriginalFieldLaw
open scoped Classical BigOperators Topology
open private markedMono markedAdd from FifthIncomingPublic
set_option maxHeartbeats 7500000
set_option maxRecDepth 17000
set_option linter.hashCommand false
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def rare (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q) : Prop :=
  ¬IsUnit (Q:ZMod N) ∨ NativeLateMainDeficiency.scarcity q (y N) (M N) (sourceWidth k N i) (lowEdge s) Q r t

private def nonunitFlag (N Q : ℕ) : ℝ :=
  if IsUnit (Q:ZMod N) then 0 else 1

private theorem prospectiveNonunit {q M N : ℕ} [NeZero q] :
    FifthChildRationalGrid.markedMean q M
      (fun Q _ _=>nonunitFlag N Q)≤
    originalMean M (fun Q _=>nonunitFlag N Q) := by
  let b := nonunitFlag N
  have point (Q r : ℕ) :
      (∑t : ZMod q,if admissible q Q r t then b Q else 0)≤q*b Q := by
    have a := sum_le_sum (s:=univ) (fun (t : ZMod q) _=>show (if admissible q Q r t then b Q else 0)≤b Q by
      split
      · exact le_rfl
      · dsimp only [b,nonunitFlag]
        split <;> norm_num)
    simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] using a
  unfold FifthChildRationalGrid.markedMean
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))).mpr
  have p := originalMono M _ _ (fun Q _ r _=>point Q r)
  rw [originalScale] at p
  exact p.trans_eq (mul_comm _ _)

theorem priceDecay {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s → ∀q : Incoming k N,
      q.val≤childCeiling k N i →
      NativeLateMainDeficiency.price q.val (y N) (M N) (sourceWidth k N i) (lowEdge s)≤
        exp (-workScale N/800) := by
  have grow := (tendsto_exp_mul_div_rpow_atTop 2 (1/800) (by norm_num : (0:ℝ)<1/800)).comp workTop
  filter_upwards [NativeLateMainPoolPrices.poolFloor late rh grh,actualGuards late,mainRanges,
    workTop.eventually_ge_atTop 10000,grow.eventually_ge_atTop 510000] with N floor guard main big growth
  intro i s hs q qY
  let V := sourceWidth k N i
  let T := productEnd (M N) V
  let W := workScale N
  let m := sourceReference q.val (y N) (M N) V (lowEdge s)
  have g := guard i s hs
  have vp : 0<V := (by decide : 0<32).trans_le g.widthLarge
  have M32 : 32≤M N := g.fieldLarge
  have Tp : 0<T := by
    dsimp only [T,productEnd,numeratorEnd]
    exact Nat.mul_pos (Nat.div_pos ((by decide : 8≤32).trans (M32.trans
      (Nat.le_mul_of_pos_right _ vp))) (by decide)) vp
  have TM : T≤(M N)^2 := calc
    _ ≤ M N*V*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = M N*V^2 := by ring
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul_left (M N) g.widthCap
  have Mu : log (M N:ℝ)≤(5/4:ℝ)*W := main.2.2.2.2.2.1
  have Wp : 0<W := by linarith only [big]
  have Tl : (T.size:ℝ)≤6*W := by
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M N:ℝ)^2 by exact_mod_cast TM)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [logSize Tp,h,Mu,big]
  have poly : 67584*log (M N:ℝ)*(T.size:ℝ)≤510000*W^2 := by
    have t := mul_le_mul Mu Tl (Nat.cast_nonneg _) (by positivity : 0≤(5/4:ℝ)*W)
    nlinarith only [t,sq_nonneg W]
  have eg : 510000*W^2≤exp (W/800) := by
    change 510000≤exp ((1/800:ℝ)*W)/W^(2:ℝ) at growth
    rw [rpow_two] at growth
    have o := (le_div_iff₀ (sq_pos_of_pos Wp)).mp growth
    simpa only [div_eq_mul_inv,one_mul,mul_comm W] using o
  have d := floor i s hs q qY
  have mp : 0<m := (exp_pos _).trans_le d
  change 67584*log (M N:ℝ)*(T.size:ℝ)/m≤_
  calc
    _ ≤ exp (W/800)/m := div_le_div_of_nonneg_right (poly.trans eg) mp.le
    _ ≤ exp (W/800)/exp (W/400) := div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) d
    _ = _ := by rw [←exp_sub];congr 1;ring

/-- Both laws are normalized only after the native marking and setup
weights have been counted. A field prime dividing N has zero observed
count and is charged even if the prospective rational fibre is large. -/
theorem normalized {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (K : ℝ) (Kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(i : Fin 5) (s : ℕ),Bands N i s →
      ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
      (large : 64≤N.size) (env : 0<envSize (M N)),
    let P := NativeLateMainJointLaw.law k N (M N) (n+2) large env
    let R := PhysicalRootedLaw.mark (q:=q.val) base.form
    let mass := PhysicalRootedLaw.count P R (fun _=>1)
    0<mass ∧ ∀mp : 0<mass,
      let J := PhysicalRootedLaw.rooted P R mp
      let A := fun z : PhysicalRootedLaw.Tape×ZMod q.val=>NativeLateMainJointLaw.accepted (N:=N) base.form z.1
      let F := fun z : PhysicalRootedLaw.Tape×ZMod q.val=>rare k N i s q.val z.1.1.1 z.1.1.2 z.2
      1/2≤J.prob A ∧ J.prob F≤exp (-(K*H N)) ∧ (conditioned J A).prob F≤2*exp (-(K*H N)) := by
  filter_upwards [NativeLateMainJointLaw.massBounds late rh,NativeLateMainMark.original late rh,
    NativeLateMainDeficiency.prospective late rh grh,priceDecay late rh grh,
    PhysicalRationalNonunit.original rh (K+2) (by linarith only [Kp]),timeTop.eventually_ge_atTop 100,
    scaleTop.eventually_ge_atTop (800*(K+2))]
    with N joint mark rareR rareDecay nonunit Hbig scale
  intro nz odd rough i s hs q qY n d B₂ base large env P R mass
  let f := base.form
  let Jdata := joint odd rough n d q base large env
  have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le Jdata.1
  refine ⟨mp,?_⟩
  intro mp J A F
  let t := fun Q r (x : ZMod q.val)=>if rare k N i s q.val Q r x then (1:ℝ) else 0
  let t₀ := fun (Q _r : ℕ) (_x : ZMod q.val)=>nonunitFlag N Q
  let t₁ := fun Q r (x : ZMod q.val)=>if NativeLateMainDeficiency.scarcity q.val (y N) (M N)
    (sourceWidth k N i) (lowEdge s) Q r x then (1:ℝ) else 0
  have rel := FifthChildRationalGrid.markedMono q.val (M N) t (fun Q r x=>t₀ Q r x+t₁ Q r x)
    (fun Q _ r _ x _=>by
      by_cases h0 : IsUnit (Q:ZMod N) <;>
      by_cases h1 : NativeLateMainDeficiency.scarcity q.val (y N) (M N) (sourceWidth k N i) (lowEdge s) Q r x <;>
      simp [t,t₀,t₁,rare,nonunitFlag,h0,h1])
  rw [FifthChildRationalGrid.markedAdd] at rel
  have t0 := prospectiveNonunit (q:=q.val) (M:=M N) (N:=N)
  have t1 := rareR i s hs q qY
  have w : 800*(K+2)*H N≤workScale N := mul_le_mul_of_nonneg_right scale (by linarith only [Hbig])
  have e := exp_le_exp.mpr (show -workScale N/800≤-((K+2)*H N) by linarith only [w])
  have t0' : FifthChildRationalGrid.markedMean q.val (M N) t₀≤exp (-((K+2)*H N)) := t0.trans nonunit
  have t1' : FifthChildRationalGrid.markedMean q.val (M N) t₁≤exp (-((K+2)*H N)) :=
    t1.trans ((rareDecay i s hs q qY).trans e)
  have b := rel.trans (add_le_add t0' t1')
  let X := fun Q r x (_xs : List (Option ℤ))=>t Q r x
  have sum := (mark n d q large f).2.2 t (fun _ _ _ _ _ _=>by dsimp only [t];split <;> norm_num)
  have norm := PhysicalRootedLaw.mean P R mp (NativeLateMainJointLaw.lift X)
  have h : J.prob F=markedMean (originalSampler k N large) (M N) f X/mass := by
    change J.mean (NativeLateMainJointLaw.lift X)=_
    rw [norm,NativeLateMainJointLaw.original (k:=k) large env f X]
  have keep := (Jdata.2.2 mp).1
  have price : 48*exp (-((K+2)*H N))≤exp (-(K*H N)) := by
    calc
      _ = exp (log 48-((K+2)*H N)) := by rw [sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ)<48)]
      _ ≤ _ := exp_le_exp.mpr (by linarith only [Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48)])
  have cap : J.prob F≤exp (-(K*H N)) := by
    rw [h]
    apply (div_le_iff₀ mp).mpr
    have num := sum.trans (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤3))
    have den := mul_le_mul_of_nonneg_left Jdata.1 (exp_pos (-(K*H N))).le
    linarith only [num,den,price]
  have sub := (AcceptedCountTransfer.restrict_test J A F).trans cap
  have nonneg : 0≤(conditioned J A).prob F :=
    (conditioned J A).mean_nonneg (fun _ _=>by split <;> norm_num)
  exact ⟨keep,cap,by linarith only [sub,mul_le_mul_of_nonneg_right keep nonneg]⟩

end NativeLateMainRare
set_option linter.hashCommand false in
#print axioms NativeLateMainRare.priceDecay
set_option linter.hashCommand false in
#print axioms NativeLateMainRare.normalized
