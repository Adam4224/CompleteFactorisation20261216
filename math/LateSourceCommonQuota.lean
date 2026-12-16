module

public import LateMainSourceSharp
public import LateInternalCounterQuotas
public import MainRoutedRaw
import all MainRoutedRaw

@[expose] public section

/-! Astra 6.2. For the shared high raw counter the existing all-five tagged rational estimate has strict room even as the schedule reserve tends to zero. -/
noncomputable section
namespace LateSourceCommonQuota
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (points workTop)
open FifthPrintedStoppedSource (algebraicInverse rawInverse)
open MainRoutedSchedule (Tagged)
open LateInternalCounterQuotas (reserveQ reservePos slack slackPos)
open NativeLateMainSchedule (sourceWidth)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (ordinary observed)
open NativeLateMainOwnRare (rationalReference deficient)
open LateMainSourceCleanPoint (Bad clean fails ownBad localMean)
open NativeLateMainOwn (ownInputs referencePrice)
open MainPrivateGenusLimit (Rough)
open FifthIncomingPublic (BaseFamily)
open private inverseFromTime pointsSubset rawBoxBound from MainRoutedRaw
open scoped Classical Topology BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 7600000

theorem margin :
    (FifthPrintedRawQuota.internalLoss:ℝ)-(419/1000000:ℝ)=109800321719/5583719424000000 ∧
    (FifthPrintedRawQuota.sourceLoss:ℝ)<419/1000000 := by
  norm_num [FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.sourceLoss,
    FifthPrintedRawQuota.alpha,FifthPrintedRawQuota.kappa,FifthPrintedRawQuota.delta,
    FifthPrintedRawQuota.shrink,FifthPrintedRawQuota.theta]

def a (k : ℕ) : ℝ := 5063/15000+slack k
def c : ℝ := 419/1000000

theorem price (k : ℕ) : ∀ᶠ N : ℕ in atTop,
    exp (a k*H N)≤(algebraicInverse (reserveQ k) N:ℝ) ∧
    exp ((a k+c)*H N)≤(rawInverse (reserveQ k) N:ℝ) := by
  let t:=FifthPrintedRawQuota.theta/3+reserveQ k
  let u:=FifthPrintedRawQuota.high (reserveQ k)
  have rp : 0<(reserveQ k:ℝ) := by exact_mod_cast reservePos k
  have ct : a k<(83/100:ℝ)*(t:ℝ) := by
    simp only [a,slack,t,FifthPrintedRawQuota.theta]
    push_cast
    linarith only [rp]
  have cx : c≤max (FifthPrintedRawQuota.internalLoss:ℝ) (FifthPrintedRawQuota.sourceLoss:ℝ) :=
    (show c≤(FifthPrintedRawQuota.internalLoss:ℝ) by dsimp only [c];linarith only [margin.1]).trans (le_max_left _ _)
  have cu : a k+c<(83/100:ℝ)*(u:ℝ) := by
    simp only [a,slack,u,FifthPrintedRawQuota.high]
    push_cast
    norm_num only [FifthPrintedRawQuota.theta,FifthPrintedRawQuota.delta,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast] at *
    linarith only [rp,cx]
  have tp : 0<t := add_pos (by norm_num [FifthPrintedRawQuota.theta]) (reservePos k)
  have up : 0<u := by
    have hp : 0<a k+c := add_pos (add_pos (by norm_num) (slackPos k)) (by norm_num [c])
    exact_mod_cast (show (0:ℝ)<(u:ℝ) by nlinarith only [hp,cu])
  filter_upwards [inverseFromTime t tp _ ct,inverseFromTime u up _ cu] with N h g
  exact ⟨h,g⟩

def domain (k N : ℕ) (i : Fin 5) (p Q r : ℕ) :=
  FifthChildRationalPopulation.rawBox p (M N) (sourceWidth k N i) Q r ((r:ZMod p)*(Q:ZMod p)⁻¹)

theorem padding {k N p Q r : ℕ} {i : Fin 5} (pp : p.Prime) (hq : Q∈fieldPrimes (M N))
    (hr : r∈offsets (M N)) (pQ : p<Q) (nonempty : (rationalPoints k N i p Q r).Nonempty)
    (vol : 1≤(sourceWidth k N i:ℝ)^2/p) :
    (FifthChildRationalPopulation.rankSpace (domain k N i p Q r).card:ℝ)≤6*((sourceWidth k N i:ℝ)^2/p) := by
  let T:=domain k N i p Q r
  let V:=sourceWidth k N i
  have sub : rationalPoints k N i p Q r⊆T := pointsSubset pp hq hr pQ
  have pos := (card_pos.mpr nonempty).trans_le (card_le_card sub)
  have bound := rawBoxBound pp hq hr pQ nonempty
  have b : (T.card:ℝ)≤2*((V^2/p:ℕ):ℝ)+1 := by exact_mod_cast bound
  have fl : ((V^2/p:ℕ):ℝ)≤(V:ℝ)^2/p := by rw [←Nat.cast_pow];exact Nat.cast_div_le
  have z : (FifthChildRationalPopulation.rankSpace T.card:ℝ)≤2*T.card := by
    exact_mod_cast (FifthChildRationalPopulation.rankSpaceBounds pos).2
  change (FifthChildRationalPopulation.rankSpace T.card:ℝ)≤6*((V:ℝ)^2/p)
  change (1:ℝ)≤(V:ℝ)^2/p at vol
  linarith only [b,fl,z,vol]

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀(i : Fin 5) (p n : ℕ),
    Tagged N i p → n+2=mainDegree N → ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) G) (large : 64≤N.size) (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀{ι : Type} (q : ι→ℕ) (bad : Bad q) (xs : List (Option ℤ)) (retained : Bool),
    ¬fails q bad (N:=N) retained k i p Q r large (F.form Q r) xs →
    let C:=clean q bad k N n i p Q r (F.form Q r) xs
    let R:=rationalPoints k N i p Q r
    let Z:=ordinary k N i p Q r (F.form Q r) xs
    R.card≤4*algebraicInverse (reserveQ k) N*C.card ∧
      Z.card≤2*C.card ∧
      FifthChildRationalPopulation.rankSpace (domain k N i p Q r).card≤256*rawInverse (reserveQ k) N*C.card := by
  filter_upwards [price k,referencePrice late rh,LateMainSourceSharp.meanLower late rh grh (slack k) (slackPos k),
    ownInputs late,workTop.eventually_ge_atTop 1] with N pay ref alg shape Wbig
  intro nz odd rough i p n tag dn G irr mon bd F large Q r hQ hr ι q bad xs retained good C R Z
  let V:=sourceWidth k N i
  let μ:=localMean (N:=N) retained k i p Q r large (F.form Q r)
  have unit : IsUnit (Q:ZMod N) := Classical.not_not.mp (fun u=>good (Or.inl (Or.inl (Or.inl u))))
  have dense : rationalReference k N i p/2≤(R.card:ℝ) := le_of_not_gt (fun h=>good (Or.inl (Or.inl (Or.inr h))))
  have algGood : μ≤4*(C.card:ℝ) := by
    have h : μ/4≤(C.card:ℝ) := le_of_not_gt (fun w=>good (Or.inr (Or.inl w)))
    linarith only [h]
  have zGood : (Z.card:ℝ)≤2*(C.card:ℝ) := by
    have h : observed (N:=N) k i p Q r (F.form Q r) xs/2≤(C.card:ℝ) := le_of_not_gt (fun w=>good (Or.inr (Or.inr w)))
    simp only [observed,if_pos unit,NativeLateMainFixedCount.potential] at h
    linarith only [h]
  obtain ⟨_,_,_,short,_,_,_,_,_,_,_,_,_,_,volume⟩:=shape i p tag
  have pQ : p<Q := ((le_max_left _ _).trans ((le_max_left _ _).trans short)).trans_lt (fieldPrimeData hQ).2.1
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr tag.1.pos
  let v:=(V:ℝ)^2/p
  have vpos : 0<v := div_pos (sq_pos_of_pos vp) hp
  have v1 : 1≤v := by
    apply (log_le_log_iff zero_lt_one vpos).mp
    rw [log_one]
    dsimp only [v]
    rw [log_div (sq_pos_of_pos vp).ne' hp.ne',log_pow]
    norm_num
    linarith only [volume,Wbig]
  let x:=a k*H N
  let y:=c*H N
  have rr : v*exp (-y)≤rationalReference k N i p := ref i p tag
  have mp := (mul_pos vpos (exp_pos _)).trans_le rr
  have present := card_pos.mp (Nat.cast_pos.mp ((half_pos mp).trans_le dense))
  have padded := padding tag.1 hQ hr pQ present v1
  have al : (R.card:ℝ)*exp (-x)≤μ := alg odd rough i p n tag dn irr mon bd F large Q r hQ hr unit retained
  have cancel (x : ℝ) : exp (-x)*exp x=1 := by rw [←exp_add];simp
  have ratio : (R.card:ℝ)≤μ*exp x := by
    have h:=mul_le_mul_of_nonneg_right al (exp_pos x).le
    rwa [mul_assoc,cancel,mul_one] at h
  have raw0 : v≤2*(R.card:ℝ)*exp y := by
    have h := mul_le_mul_of_nonneg_right (show v*exp (-y)≤2*(R.card:ℝ) by linarith only [rr,dense]) (exp_pos y).le
    rwa [mul_assoc,cancel,mul_one] at h
  have C0 : 0≤(C.card:ℝ) := Nat.cast_nonneg _
  have ac:=ratio.trans (mul_le_mul_of_nonneg_right algGood (exp_pos x).le)
  have aq:=ac.trans (mul_le_mul_of_nonneg_left pay.1 (mul_nonneg (by norm_num : (0:ℝ)≤4) C0))
  have raw1 : v≤8*(C.card:ℝ)*exp (x+y) :=
    (raw0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ac (by norm_num)) (exp_pos y).le)).trans_eq
      (by rw [exp_add];ring)
  have cp : exp (x+y)≤(rawInverse (reserveQ k) N:ℝ) := by
    rw [show x+y=(a k+c)*H N by dsimp only [x,y];ring];exact pay.2
  have rq:=raw1.trans (mul_le_mul_of_nonneg_left cp (mul_nonneg (by norm_num : (0:ℝ)≤8) C0))
  have zero:=mul_nonneg (Nat.cast_nonneg (rawInverse (reserveQ k) N) : (0:ℝ)≤_) C0
  change (FifthChildRationalPopulation.rankSpace (domain k N i p Q r).card:ℝ)≤6*v at padded
  exact ⟨by exact_mod_cast (show (R.card:ℝ)≤4*(algebraicInverse (reserveQ k) N:ℝ)*C.card by nlinarith only [aq]),
    by exact_mod_cast zGood,
    by exact_mod_cast (show (FifthChildRationalPopulation.rankSpace (domain k N i p Q r).card:ℝ)≤
      256*(rawInverse (reserveQ k) N:ℝ)*C.card by nlinarith only [rq,padded,zero])⟩

end LateSourceCommonQuota
set_option linter.hashCommand false in
#print axioms LateSourceCommonQuota.actual
