module

public import GuardedCantorPopulation
public import RecognitionOrders
public import SmallPart

@[expose] public section

/-! Astra 6.2. Supply and amplification for the actual genus-two
recognizer from the RH order population and the published fibre theorem. -/
noncomputable section
namespace GuardedCantorRecognition
open Polynomial Filter Real GenusTwoCompositeDraw GuardedCantorSpecialize GuardedCantorPopulation
open scoped Polynomial Classical BigOperators Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

def time (p : ℕ) : ℝ := RecognitionTarget.Y (Real.log p)
def smoothCut (p : ℕ) : ℕ := ⌊Real.exp (time p)⌋₊
def orderSet (p : ℕ) : Finset ℕ := RecognitionOrders.orders (p:ℝ) (smoothCut p)

def multiplicity (p : ℕ) : ℝ :=
  Real.exp (9*Real.log p/2)/(24000*(Real.log p)^2*(Real.log (Real.log p))^2)

/-- LPP II, Theorem 1.1 with the affine class-group/Jacobian
identification. The multiplicity concerns distinct raw quintics,
including arbitrary leading coefficients, measured by reduced
representatives rather than requiring a formal Jacobian library. -/
def PublishedFibres : Prop :=
  ∀ (p : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)], 8100<p →
    ∃ (curves : Finset (ZMod p)[X]) (exceptions : Finset ℕ), exceptions.card≤p ∧
      (∀ f∈curves,f.natDegree=5 ∧ Squarefree f) ∧
      ∀ t : ℕ,(p:ℝ)^2-(p:ℝ)*Real.sqrt p/2≤(t:ℝ) →
        (t:ℝ)≤(p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 → t∉exceptions →
          multiplicity p≤((curves.filter (fun f=>GuardedCantorPopulation.orderOf f=t)).card:ℝ)

def successMass (a z : ℕ) [NeZero a] [Fact (1<a)] : ℝ :=
  (Nat.card {b : Bits a // inRange b ∧ verifiedSplit (primeStages a z) (fromBits b)}:ℝ)/
    ((2:ℝ)^a.size)^8

theorem orderCentral {p t : ℕ} (hp : 1≤p) (ht : t∈orderSet p) :
    (p:ℝ)^2-(p:ℝ)*Real.sqrt p/2<(t:ℝ) ∧
    (t:ℝ)<(p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 ∧ p^2/2≤t ∧ t≤2*p^2 := by
  obtain ⟨_,lo,hi,_,_⟩ := Finset.mem_filter.mp ht
  have pr : (1:ℝ)≤p := by exact_mod_cast hp
  have sq : Real.sqrt (p:ℝ)≤p := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right pr (show 0≤(p:ℝ) by positivity)]
  have m := mul_le_mul_of_nonneg_left sq (show 0≤(p:ℝ) by positivity)
  have take : ((p^2/2:ℕ):ℝ)≤(p:ℝ)^2/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast Nat.div_mul_le_self (p^2) 2
  refine ⟨lo,hi,?_,?_⟩
  · have upper : (p:ℝ)^2/2≤(t:ℝ) := by nlinarith only [lo,m]
    exact_mod_cast take.trans upper
  · have cap : (t:ℝ)≤2*(p:ℝ)^2 := by nlinarith only [hi,m,sq_nonneg (p:ℝ)]
    exact_mod_cast cap

theorem orderSmooth {p z t : ℕ} (cut : smoothCut p≤z) (ht : t∈orderSet p) :
    ∃ m,t=2*m ∧ Odd m ∧ (∀ l,l.Prime → l∣m → l≤z) := by
  obtain ⟨_,_,_,⟨m,e,odd⟩,smooth⟩ := Finset.mem_filter.mp ht
  refine ⟨m,e,odd,?_⟩
  intro l lp ld
  have td : m∣t := e ▸ dvd_mul_left m 2
  exact (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp smooth l lp (ld.trans td))).trans cut

theorem finiteOrderBlock (lpp : PublishedFibres) {p a q : ℕ}
    [NeZero p] [Fact p.Prime] [Fact (1<p)] [NeZero a] [Fact (1<a)]
    [NeZero q] [Fact q.Prime] [Fact (1<q)] (hp : 8100<p) (attach : p*q∣a) (cop : p.Coprime q)
    {z : ℕ} (cut : smoothCut p≤z) :
    (((((orderSet p).card-p)*⌊multiplicity p⌋₊*(p^2/2-(14*p+3))):ℕ):ℝ)/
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
    exact_mod_cast (Nat.floor_le (by unfold multiplicity; positivity)).trans b
  · exact fun t ht => (orderCentral p1 ht).2.2
  · exact fun _ ht => orderSmooth cut ht

private theorem logTop : Tendsto (fun p : ℕ => Real.log (p:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem eventualPrices (rh : RiemannHypothesis) {τ : ℝ} (positive : 0<τ) (small : τ≤1) :
    ∀ᶠ p : ℕ in atTop,
      0≤time p ∧
      Real.exp (3*Real.log p/2-(1+τ)*time p)/2≤(((orderSet p).card-p:ℕ):ℝ) ∧
      Real.exp (9*Real.log p/2-τ*time p)≤(⌊multiplicity p⌋₊:ℝ) ∧
      Real.exp (-τ*time p)≤1/6144 := by
  have loglog := Real.tendsto_log_atTop.comp logTop
  filter_upwards [RecognitionOrders.everyPrime rh positive,
    logTop.eventually RecognitionTarget.freqEventually, eventually_ge_atTop (2:ℕ),
    loglog.eventually_ge_atTop (max 48000 (5/τ))] with p raw cube pbig huge
  let s := Real.log (p:ℝ)
  let w := Real.log s
  let T := time p
  have p2 : (2:ℝ)≤p := by exact_mod_cast pbig
  have spos : 0<s := Real.log_pos (by linarith only [p2])
  have wbig : 48000≤w := (le_max_left _ _).trans huge
  have ww : 0<w := by linarith only [wbig]
  have wc : w^3≤s := cube
  have sge : 4≤s := by
    have h := Real.log_le_sub_one_of_pos spos
    linarith only [h,wbig]
  have t0 : 0≤T := by change 0≤Real.sqrt (s*w); positivity
  have tsq : T^2=s*w := Real.sq_sqrt (mul_nonneg spos.le ww.le)
  have wsq : w^2≤T := by
    change w^2≤Real.sqrt (s*w)
    apply (Real.le_sqrt (sq_nonneg w) (mul_nonneg spos.le ww.le)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right wc ww.le]
  have ts : T≤s/8 := by
    have w8 : 8≤w := by linarith only [wbig]
    have h64 : 64≤w^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr w8) (by linarith only [w8] : 0≤w+8)]
    have hsw : 64*w≤s := by
      have b := mul_le_mul_of_nonneg_right h64 ww.le
      nlinarith only [b,wc]
    have cap := mul_le_mul_of_nonneg_right hsw spos.le
    exact (pow_le_pow_iff_left₀ t0 (by positivity) (by decide : 2≠0)).mp
      (by nlinarith only [cap,tsq])
  have τw : 5≤τ*w := by
    have e : 5/τ≤w := (le_max_right _ _).trans huge
    simpa only [mul_comm] using (div_le_iff₀ positive).mp e
  have τT : 48000+4*w≤τ*T := by
    have h₁ := mul_le_mul_of_nonneg_right τw ww.le
    have h₂ := mul_le_mul_of_nonneg_left wsq positive.le
    nlinarith only [h₁,h₂,wbig]
  refine ⟨t0,?_,?_,?_⟩
  · let A := Real.exp (3*s/2-(1+τ)*T)
    have orders : A≤((orderSet p).card:ℝ) := raw
    have loss : (1+τ)*T≤s/4 := by
      nlinarith only [mul_le_mul_of_nonneg_right small t0,ts]
    have ln : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have ep : 2*(p:ℝ)≤A := by
      have exp := Real.exp_le_exp.mpr (show Real.log 2+s≤3*s/2-(1+τ)*T by linarith only [ln,sge,loss])
      rwa [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),
        show Real.exp s=(p:ℝ) from Real.exp_log (by positivity)] at exp
    have n : p≤(orderSet p).card := by
      have z : (p:ℝ)≤((orderSet p).card:ℝ) := by linarith only [ep,orders,p2]
      exact_mod_cast z
    change A/2≤((((orderSet p).card-p):ℕ):ℝ)
    rw [Nat.cast_sub n]
    linarith only [ep,orders]
  · let D := 24000*s^2*w^2
    have dp : 0<D := by dsimp only [D]; positivity
    have expD : 2*D≤Real.exp (τ*T) := by
      have fact : 2*D=48000*s^2*w^2 := by dsimp only [D]; ring
      rw [fact]
      have pos : 0<48000*s^2*w^2 := by positivity
      rw [←Real.exp_log pos,Real.exp_le_exp,Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num : (48000:ℝ)≠0) (by positivity),
        Real.log_pow,Real.log_pow]
      have l48000 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48000)
      have logw := Real.log_le_sub_one_of_pos ww
      norm_num only [Nat.cast_ofNat]
      linarith only [l48000, logw,τT]
    let B := Real.exp (9*s/2-τ*T)
    have geB : 1≤B := by
      have loss := mul_le_mul_of_nonneg_right small t0
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [sge,ts,loss])
    have m : 2*B≤multiplicity p := by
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
    have fl := Nat.lt_floor_add_one (multiplicity p)
    change B≤(⌊multiplicity p⌋₊:ℝ)
    linarith only [fl,m,geB]
  · rw [←Real.exp_log (by norm_num : (0:ℝ)<1/6144),Real.exp_le_exp,
      Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (6144:ℝ)≠0),Real.log_one,zero_sub]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6144)
    change -τ*T≤-Real.log 6144
    linarith only [h,τT,ww]

private theorem deletionPrice {p : ℕ} (hp : 8100<p) :
    (p:ℝ)^2/4≤((p^2/2-(14*p+3):ℕ):ℝ) := by
  have h : 200*p≤p^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right p (show 200≤p by omega)
  have fit : p^2≤((p^2/2-(14*p+3)):ℕ)*4 := by omega
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by exact_mod_cast fit)

/-- Sufficiently large target primes have the actual single-block
probability, uniformly in the size of the remaining modulus and
the second prime. The RH order-set premise is discharged here. -/
theorem singleBlock (rh : RiemannHypothesis) (lpp : PublishedFibres) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ p : ℕ in atTop, ∀ (a q : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)]
      [NeZero a] [Fact (1<a)] [NeZero q] [Fact q.Prime] [Fact (1<q)],
      p*q∣a → p.Coprime q → ∀ z,smoothCut p≤z →
        Real.exp (-(1+eps)*time p)≤successMass a z := by
  let τ := min 1 (eps/4)
  have tp : 0<τ := lt_min (by norm_num) (by positivity)
  have t1 : τ≤1 := min_le_left _ _
  have td : τ≤eps/4 := min_le_right _ _
  filter_upwards [eventualPrices rh tp t1,eventually_ge_atTop (8101:ℕ)] with p prices hp
  intro a q _ _ _ _ _ _ _ _ pa pc z cut
  have ppos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  obtain ⟨t0,order,count,constant⟩ := prices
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
      simpa only [Nat.cast_mul] using finiteOrderBlock lpp (show 8100<p by omega) pa pc cut)

def cutoffBits (y : ℕ) : ℕ :=
  let n := y.size*y.size.size
  let r := n.sqrt
  if r^2=n then r else r+1

def cutoff (y : ℕ) : ℕ := 2^(cutoffBits y)

theorem cutoffBitsSq (y : ℕ) : y.size*y.size.size≤(cutoffBits y)^2 := by
  unfold cutoffBits
  dsimp only
  split
  · omega
  · exact (Nat.lt_succ_sqrt' _).le

theorem cutoffBitsExact (y : ℕ) : cutoffBits y=⌈Real.sqrt ((y.size*y.size.size:ℕ):ℝ)⌉₊ := by
  let n := y.size*y.size.size
  let r := n.sqrt
  have high : Real.sqrt (n:ℝ)<((r+1:ℕ):ℝ) := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n
  change (if r^2=n then r else r+1)=_
  split
  next eq =>
    have eq' : Real.sqrt (n:ℝ)=(r:ℝ) := by
      have e : ((r:ℝ)^2)=(n:ℝ) := by exact_mod_cast eq
      rw [←e,Real.sqrt_sq (by positivity)]
    rw [eq',Nat.ceil_natCast]
  next ne =>
    symm
    apply (Nat.ceil_eq_iff (by omega : r+1≠0)).mpr
    rw [Nat.add_sub_cancel]
    refine ⟨?_,high.le⟩
    have rl : r^2<n := lt_of_le_of_ne (Nat.sqrt_le' n) ne
    exact (Real.lt_sqrt (by positivity)).mpr (by exact_mod_cast rl)

private theorem bitTop : Tendsto cutoffBits atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2^(k^2):ℕ)] with y hy
  have q : k^2<y.size := Nat.lt_size.mpr hy
  have pos : 0<y.size := by omega
  have flat : y.size≤y.size*y.size.size := by
    simpa using Nat.mul_le_mul_left y.size (Nat.size_pos.mpr pos)
  have sq := q.le.trans (flat.trans (cutoffBitsSq y))
  by_contra h
  have lt := Nat.mul_self_lt_mul_self_iff.mpr (lt_of_not_ge h)
  rw [←pow_two,←pow_two] at lt
  exact (not_lt_of_ge sq) lt

private theorem cutoffTop : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [bitTop.eventually_ge_atTop k] with y e
  exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := k))).trans (Nat.pow_le_pow_right (by decide) e)

private theorem logSize {n : ℕ} (n0 : 0<n) : Real.log (n:ℝ)≤(n.size:ℝ)*Real.log 2 := by
  have h : (n:ℝ)≤(2:ℝ)^n.size := by exact_mod_cast (Nat.lt_size_self n).le
  have e := Real.log_le_log (by exact_mod_cast n0) h
  rwa [Real.log_pow] at e

private theorem logFour {y : ℕ} (hp : 4≤y) : 1≤Real.log (y:ℝ) := by
  have lo : (4:ℝ)≤y := by exact_mod_cast hp
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at l2
  have e := Real.log_le_log (by norm_num : (0:ℝ)<4) lo
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at e
  norm_num at l2 e
  linarith only [l2,e]

theorem timeLeCutoff {p y : ℕ} (p4 : 4≤p) (py : p≤y) :
    time p≤(cutoffBits y:ℝ)*Real.log 2 := by
  have y4 := p4.trans py
  have pp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have yp : 0<y := by omega
  have s : Real.log (p:ℝ)≤Real.log (y:ℝ) := Real.log_le_log pp (by exact_mod_cast py)
  have w := Real.log_le_log (by linarith only [logFour p4]) s
  have ln := logSize yp
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have low : Real.log (y:ℝ)≤y.size := ln.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith only [l2] : Real.log 2≤1) (by positivity : 0≤(y.size:ℝ)))
  have loglog : Real.log (Real.log (y:ℝ))≤(y.size.size:ℝ)*Real.log 2 :=
    (Real.log_le_log (by linarith only [logFour y4]) low).trans
      (logSize (Nat.size_pos.mpr yp))
  have wl : 0≤Real.log (Real.log (p:ℝ)) := Real.log_nonneg (logFour p4)
  have kb : ((y.size:ℝ)*(y.size.size:ℝ))≤(cutoffBits y:ℝ)^2 := by exact_mod_cast cutoffBitsSq y
  have product := mul_le_mul (s.trans ln) (w.trans loglog) wl (by positivity : 0≤(y.size:ℝ)*Real.log 2)
  have bound := mul_le_mul_of_nonneg_right kb (sq_nonneg (Real.log 2))
  unfold time RecognitionTarget.Y
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith only [product,bound]

theorem orderCutoff {p y : ℕ} (p4 : 4≤p) (py : p≤y) : smoothCut p≤cutoff y := by
  have e := Real.exp_le_exp.mpr (timeLeCutoff p4 py)
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at e
  exact_mod_cast (Nat.floor_le (Real.exp_pos (time p)).le).trans e

private theorem lossRate {p y : ℕ} (p4 : 4≤p) (py : p≤y) :
    1/(SmallPart.lossDen (cutoffBits y):ℝ)≤Real.exp (-(2001/2000:ℝ)*time p) := by
  let k := cutoffBits y
  let l := SmallPart.ceilDiv (2001*k) 2000
  have cap : 2001*k≤2000*l := by
    change 2001*k≤2000*((2001*k+2000-1)/2000)
    omega
  have cb : (2001/2000:ℝ)*(k:ℝ)≤l := by
    rw [div_mul_eq_mul_div,mul_comm,←div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2000)).mpr
    rw [Nat.mul_comm 2001,Nat.mul_comm 2000] at cap
    exact_mod_cast cap
  have le := mul_le_mul_of_nonneg_right cb (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  have ep := mul_le_mul_of_nonneg_left (timeLeCutoff p4 py) (by norm_num : (0:ℝ)≤2001/2000)
  have e : -(l:ℝ)*Real.log 2≤-(2001/2000:ℝ)*time p := by
    rw [←mul_assoc] at ep
    linarith only [le,ep]
  have hh := Real.exp_le_exp.mpr e
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  simpa only [SmallPart.lossDen,l,Nat.cast_pow,Nat.cast_ofNat,one_div] using hh

def bitPopulation (a : ℕ) : ℕ := (2^a.size)^8

def badBlock (a z : ℕ) [NeZero a] [Fact (1<a)] : ℕ :=
  Nat.card {b : Bits a // ¬(inRange b ∧ verifiedSplit (primeStages a z) (fromBits b))}

private theorem blockPartition (a z : ℕ) [NeZero a] [Fact (1<a)] :
    badBlock a z + Nat.card {b : Bits a // inRange b ∧ verifiedSplit (primeStages a z) (fromBits b)}
      = bitPopulation a := by
  let P : Bits a→Prop := fun b => inRange b ∧ verifiedSplit (primeStages a z) (fromBits b)
  letI : Fintype {b //P b} := Fintype.ofFinite _
  letI : Fintype {b //¬P b} := Fintype.ofFinite _
  change Nat.card {b //¬P b}+Nat.card {b //P b}=bitPopulation a
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,bitPopulation]
  have h := Fintype.card_le_of_injective (Subtype.val : {b //P b}→Bits a) Subtype.val_injective
  have e : Fintype.card (Bits a)=(2^a.size)^8 := by simp [Bits]
  omega

private theorem amplifiedFromMass {a k L : ℕ} [NeZero a] [Fact (1<a)]
    (large : 16000≤k) (mass : 1/(SmallPart.lossDen k:ℝ)≤successMass a (2^k)) :
    2^(128*L)*(badBlock a (2^k))^(SmallPart.trials k L)≤
      (bitPopulation a)^(SmallPart.trials k L) := by
  let D := SmallPart.lossDen k
  let t := bitPopulation a
  let b := badBlock a (2^k)
  let g := Nat.card {x : Bits a // inRange x ∧ verifiedSplit (primeStages a (2^k)) (fromBits x)}
  have H : b+g=t := blockPartition a (2^k)
  have Dn : 0<D := by dsimp only [D,SmallPart.lossDen]; positivity
  have tn : 0<t := by dsimp only [t,bitPopulation]; positivity
  have bb : b≤t := by omega
  have f : 1/(D:ℝ)≤(g:ℝ)/(t:ℝ) := by simpa only [D,g,t,successMass,bitPopulation,Nat.cast_pow,Nat.cast_ofNat] using mass
  have ge := (div_le_div_iff₀ (show 0<(D:ℝ) by exact_mod_cast Dn) (show 0<(t:ℝ) by exact_mod_cast tn)).mp f
  have good : t≤D*g := by
    rw [one_mul,mul_comm] at ge
    exact_mod_cast ge
  have supply : D*b≤(D-1)*t := by
    have sum : D*b+t≤D*t := by
      calc
        _ ≤ D*b+D*g := Nat.add_le_add_left good _
        _ = D*t := by rw [←Nat.mul_add,H]
    have e : D-1+1=D := Nat.sub_add_cancel (by omega)
    have endpt : (D-1)*t+t=D*t := by
      calc
        _ = ((D-1)+1)*t := by rw [Nat.add_mul,one_mul]
        _ = _ := by rw [e]
    exact Nat.add_le_add_iff_right.mp (endpt.symm ▸ sum)
  exact SmallPart.amplification large bb supply

theorem failureTapesCard (a z n : ℕ) [NeZero a] [Fact (1<a)] :
    Nat.card {xs : Fin n→Bits a // ∀ i,¬(inRange (xs i) ∧
      verifiedSplit (primeStages a z) (fromBits (xs i)))}=(badBlock a z)^n := by
  let P : Bits a→Prop := fun b => ¬(inRange b ∧ verifiedSplit (primeStages a z) (fromBits b))
  let e : {xs : Fin n→Bits a // ∀ i,P (xs i)}≃(Fin n→{b : Bits a // P b}) := {
    toFun := fun x i => ⟨x.1 i,x.2 i⟩
    invFun := fun x => ⟨fun i => (x i).1,fun i => (x i).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  letI : Fintype {b : Bits a // P b} := Fintype.ofFinite _
  change Nat.card {xs : Fin n→Bits a // ∀ i,P (xs i)}=(Nat.card {b : Bits a // P b})^n
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

/-- On an unresolved branch with target prime beyond trial division,
the printed number of independent fair-bit blocks gives the exact
finite failure inequality. -/
theorem branchAmplification (rh : RiemannHypothesis) (lpp : PublishedFibres) :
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

theorem branchStageBudget (y L : ℕ) :
    cutoff y * SmallPart.trials (cutoffBits y) L =
      2^(cutoffBits y+SmallPart.ceilDiv (1001*cutoffBits y) 1000)*L := by
  unfold cutoff SmallPart.trials
  rw [pow_add,mul_assoc]

private theorem secondPrime {a p : ℕ} (a1 : 1<a) (composite : ¬a.Prime) (pp : p.Prime) (pa : p∣a)
    (notPower : ∀ r≥2,a≠p^r) : ∃ q,q.Prime ∧ p*q∣a ∧ p.Coprime q := by
  have an : a≠0 := by omega
  by_contra! no
  have all : ∀ q,q.Prime → q∣a → q=p := by
    intro q qp qa
    by_contra ne
    have cp := (Nat.coprime_primes pp qp).mpr (Ne.symm ne)
    exact no q qp (cp.mul_dvd_of_dvd_of_dvd pa qa) cp
  let r := a.factorization p
  have factor : a.factorization=Finsupp.single p r := by
    ext q
    by_cases eq : q=p
    · subst q
      simp [r]
    · rw [Finsupp.single_eq_of_ne eq]
      apply Finsupp.notMem_support_iff.mp
      intro nq
      rw [Nat.support_factorization] at nq
      have qq := Nat.mem_primeFactors.mp nq
      exact eq (all q qq.1 qq.2.1)
  have e := Nat.eq_pow_of_factorization_eq_single an factor
  have r2 : 2≤r := by
    by_contra! rr
    interval_cases r
    · rw [pow_zero] at e
      omega
    · rw [pow_one] at e
      exact composite (e.symm ▸ pp)
  exact notPower r r2 e

private theorem finiteFailurePrice {b t k L : ℕ} (tp : 0<t)
    (h : 2^(128*L)*b^(SmallPart.trials k L)≤t^(SmallPart.trials k L)) :
    ((b:ℝ)^(SmallPart.trials k L))/((t:ℝ)^(SmallPart.trials k L))≤
      Real.exp (-64*(L:ℝ)) := by
  have e : (2:ℝ)^(128*L)*(b:ℝ)^(SmallPart.trials k L)≤(t:ℝ)^(SmallPart.trials k L) := by exact_mod_cast h
  have one : ((b:ℝ)^(SmallPart.trials k L))/((t:ℝ)^(SmallPart.trials k L))≤1/(2:ℝ)^(128*L) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [mul_comm,one_mul] using e
  apply one.trans
  have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at log2
  have compare := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤Real.log 2 by norm_num at log2 ⊢; linarith)
    (show 0≤(128:ℝ)*(L:ℝ) by positivity)
  rw [one_div,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul,←Real.exp_neg]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [compare]

/-- After trial division, primality and perfect-power handling,
any branch still containing a prime at most the target has the
printed per-branch exhaustion bound on its original fair tapes. -/
theorem unresolvedFailure (rh : RiemannHypothesis) (lpp : PublishedFibres) :
    ∀ᶠ y : ℕ in atTop, ∀ (a p L : ℕ) [NeZero a] [Fact (1<a)],
      p.Prime → cutoff y<p → p≤y → p∣a → ¬a.Prime → (∀ r≥2,a≠p^r) →
      ((badBlock a (cutoff y):ℝ)^(SmallPart.trials (cutoffBits y) L))/
        ((bitPopulation a:ℝ)^(SmallPart.trials (cutoffBits y) L))≤Real.exp (-64*(L:ℝ)) := by
  filter_upwards [branchAmplification rh lpp] with y branch
  intro a p L _ _ pp huge py pa comp notPower
  have a1 : 1<a := Fact.out
  obtain ⟨q,qp,aq,cop⟩ := secondPrime a1 comp pp pa notPower
  letI : NeZero p := ⟨pp.ne_zero⟩
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact (1<p) := ⟨pp.one_lt⟩
  letI : NeZero q := ⟨qp.ne_zero⟩
  letI : Fact q.Prime := ⟨qp⟩
  letI : Fact (1<q) := ⟨qp.one_lt⟩
  apply finiteFailurePrice (k:=cutoffBits y) (by unfold bitPopulation; positivity)
  exact branch p a q L huge py aq cop

def scalarAdditions (k : ℕ) : ℕ :=
  if k=0 then 0 else scalarAdditions k.div2+1+(if k.bodd then 1 else 0)
termination_by k
decreasing_by exact Nat.binaryRec_decreasing ‹k≠0›

theorem scalarAdditionsBound (k : ℕ) : scalarAdditions k≤2*k.size := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [scalarAdditions]
    by_cases k0 : k=0
    · simp [k0]
    rw [if_neg k0]
    have rep := Nat.bit_bodd_div2 k
    have non : Nat.bit k.bodd k.div2≠0 := rep.symm ▸ k0
    have bits : k.size=k.div2.size+1 := by
      calc
        _ = (Nat.bit k.bodd k.div2).size := congrArg Nat.size rep.symm
        _ = _ := Nat.size_bit non
    have bound := ih k.div2 (Nat.binaryRec_decreasing k0)
    cases bit : k.bodd <;> simp only [bit,Bool.false_eq_true,if_false,if_true] <;> omega

def stageAdditions (a z : ℕ) : ℕ := ((primeStages a z).map scalarAdditions).sum

theorem stageAdditionsBound {a z : ℕ} (an : a≠0) :
    stageAdditions a z≤2*(z+1)*(16*a^2).size := by
  let B := 2*(16*a^2).size
  have each (k : ℕ) (hk : k∈primeStages a z) : scalarAdditions k≤B :=
    (scalarAdditionsBound k).trans (Nat.mul_le_mul_left 2 (primeStagesBitBound an hk))
  have sum (K : List ℕ) (h : ∀ k∈K,scalarAdditions k≤B) :
      (K.map scalarAdditions).sum≤K.length*B := by
    induction K with
    | nil => simp
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (h k List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))).trans_eq (Nat.add_comm _ _)
  exact (sum _ each).trans ((Nat.mul_le_mul_right B (primeStagesLength a z)).trans_eq (by dsimp [B]; ring))

theorem setupSuccessPoint {a : ℕ} [NeZero a] [Fact (1<a)] (x : Tape a)
    {u : GuardedCantorEndpoint.Input a} (e : GuardedCantorSetup.setup x=.ok u) :
    ∃ unit : IsUnit (GuardedCantorSetup.lead x),u=GuardedCantorSetup.makeInput x unit := by
  unfold GuardedCantorSetup.setup at e
  obtain ⟨⟨unit⟩,_,e⟩ := bindOk e
  obtain ⟨_,_,e⟩ := bindOk e
  cases e
  exact ⟨unit,rfl⟩

theorem completedStageDegree {a : ℕ} [NeZero a] [Fact (1<a)] (x : Tape a)
    {u : GuardedCantorEndpoint.Input a} (e : GuardedCantorSetup.setup x=.ok u)
    (ks : List ℕ) {z : GuardedCantorStep.Pair (ZMod a)}
    (stage : GuardedCantorScalar.stages u.f ks u.point=.ok z) :
    z.u.Monic ∧ z.reduced := by
  have pos : a≠1 := by have := (Fact.out : 1<a); omega
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd pos
  letI : NeZero p := ⟨pp.ne_zero⟩
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact (1<p) := ⟨pp.one_lt⟩
  obtain ⟨unit,rfl⟩ := setupSuccessPoint x e
  have guard := GuardedCantorSetup.makeInputGoodAt pd x unit
  have h := stagesTracking pd (GuardedCantorSetup.makeInput x unit).monic
    (GuardedCantorSetup.makeInput x unit).degree guard ks
  rw [stage] at h
  exact ⟨h.monic,h.reduced⟩

#print axioms finiteOrderBlock
#print axioms singleBlock
#print axioms cutoffBitsExact
#print axioms orderCutoff
#print axioms failureTapesCard
#print axioms branchAmplification
#print axioms branchStageBudget
#print axioms unresolvedFailure
#print axioms stageAdditionsBound
#print axioms completedStageDegree

end GuardedCantorRecognition
