module

public import FifthPrintedHitPrice
public import FifthOwnRawSearch

@[expose] public section

/-! Astra 6.2. The actual finite fifth-window raw rank search within its printed quota. -/
noncomputable section
namespace FifthPrintedRawQuota
open FifthOwnRawSearch
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FifthSourcePairCase FifthOwnFieldCount FifthOwnSeparated
open scoped Classical Topology BigOperators
set_option maxRecDepth 6000

set_option maxHeartbeats 1000000 in
theorem reference (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,printedWindow N p →
      (parentV N:ℝ)^2/p*exp (-((419/1000000)*H N))≤actualReference N p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [actualRanges,primeMargins,meshRanges,mainRanges,FifthPrintedHitPrice.rawRational rh (1/1000000) (by norm_num),geometry,
    scaleTop.eventually_ge_atTop (max 1000000 (4096*u0)),timeTop.eventually_ge_atTop 100000000,actualWindowCap]
    with N shapes pm meshInfo ranges densLog g xBig Hbig cap
  intro p hp
  have pp := hp.1
  have bound := cap p hp
  obtain ⟨M32,V32,e64,_,X1,_,_,_,low,_,uy,yu,eq,shift,_⟩ := shapes p pp bound
  let M := fieldHeight N
  let V := parentV N
  let y := rationalCutoff N
  let X := cofactorTop N p
  let u := cofactorIndex N p
  let A : ℝ := (nums y M V p).card
  let B : ℝ := (dens V).card
  let P := SmoothRatios.Ψ y X
  let m := actualReference N p
  have Mp : 0<(M:ℝ) := by dsimp only [M];exact_mod_cast (show 0<fieldHeight N by omega)
  have Vp : 0<(V:ℝ) := by dsimp only [V];exact_mod_cast (show 0<parentV N by omega)
  have Vl : 0<log (V:ℝ) := log_pos (by dsimp only [V];exact_mod_cast (show 1<parentV N by omega))
  have Xp : 0<(X:ℝ) := by dsimp only [X];exact_mod_cast (show 0<cofactorTop N p by omega)
  have Pp : 0<P := SmoothRatios.positive (by exact_mod_cast X1)
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have large : u0≤u := by
    have b := (le_max_right _ _).trans xBig
    change 4096*u0≤rootScale N at b
    change rootScale N≤4096*u at low
    linarith only [b,low]
  have ALo : P/8≤A := (valid _ large (rationalBits N) M V p e64 uy yu eq).1
  have J1 : (1:ℝ)≤mesh N := by exact_mod_cast (show 1≤mesh N from (by decide : 1≤2).trans meshInfo.1)
  have priceV : primePrice V≤(V:ℝ)/32 := pm.2.2.trans (div_le_div_of_nonneg_left Vp.le
    (by norm_num : (0:ℝ)<32) (by linarith only [J1] : (32:ℝ)≤32*mesh N))
  have BLo : (V:ℝ)/(8*log (V:ℝ))≤B := denominatorCount rh V32 priceV
  have Ap := (div_pos Pp (by norm_num : (0:ℝ)<8)).trans_le ALo
  have Bp := (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)).trans_le BLo
  have mp : 0<m := div_pos (mul_pos Ap Bp) Mp
  have a := log_le_log (div_pos Pp (by norm_num : (0:ℝ)<8)) ALo
  rw [log_div Pp.ne' (by norm_num)] at a
  have b := log_le_log (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)) BLo
  rw [log_div Vp.ne' (mul_pos (by norm_num : (0:ℝ)<8) Vl).ne',log_mul (by norm_num) Vl.ne'] at b
  have den := log_le_log (exp_pos _) (densLog p hp)
  rw [log_exp] at den
  change -((1/2400+1/1000000)*H N)≤log (P/(X:ℝ)) at den
  rw [log_div Pp.ne' Xp.ne'] at den
  change log ((M:ℝ)*(V:ℝ)/(8*p))-log 2≤log (X:ℝ) at shift
  rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num : (0:ℝ)<8) ppos).ne',
    log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'] at shift
  have logForm : log m=log A+log B-log (M:ℝ) := by
    change log (A*B/(M:ℝ))=_
    rw [log_div (mul_pos Ap Bp).ne' Mp.ne',log_mul Ap.ne' Bp.ne']
  have lv : log (log (V:ℝ))≤lam N := by
    have h : log (V:ℝ)≤(9/20:ℝ)*workScale N := ranges.2.2.2.1
    have d1 : 1≤rootScale N := Real.one_le_rpow g.1 (by norm_num)
    have Wp : 0<workScale N := mul_pos (zero_lt_one.trans_le d1) (by linarith only [Hbig])
    have l := rootIdentity g.1 g.2.1
    have mm := mul_le_mul_of_nonneg_right d1 Wp.le
    rw [l,one_mul] at mm
    exact log_le_log Vl (by linarith only [mm,h,Wp])
  have lH : 1000000*lam N≤H N :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans xBig) (zero_le_one.trans g.2.1)
  have c8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have c2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have targetpos : 0<(V:ℝ)^2/p*exp (-((419/1000000)*H N)) := mul_pos (div_pos (sq_pos_of_pos Vp) ppos) (exp_pos _)
  apply (log_le_log_iff targetpos mp).mp
  rw [log_mul (div_pos (sq_pos_of_pos Vp) ppos).ne' (exp_pos _).ne',log_exp,
    log_div (sq_pos_of_pos Vp).ne' ppos.ne',log_pow,Nat.cast_ofNat]
  linarith only [a,b,den,shift,logForm,lv,lH,c8,c2,Hbig]


/-- Exact high-regime quota coefficients, in the finite R = 1024 schedule. -/
def delta : ℚ := 83/100
def alpha : ℚ := 5001/10000
def kappa : ℚ := 359/415
def theta : ℚ := 61/50
def shrink : ℚ := alpha/theta
def internalLoss : ℚ := (1+alpha*shrink/(2*kappa))/(3*delta*1024)
def sourceLoss : ℚ := (1+(alpha-shrink)/(2*kappa))/(3*delta*1024)
def high (reserve : ℚ) := theta/3 + max internalLoss sourceLoss/delta + 2*reserve
def repeats (N : ℕ) := (64*2^N.size*(N.size+1)).size
def rawCap (reserve : ℚ) (N : ℕ) : ℕ :=
  4096*(128*repeats N+repeats N)*2^⌈high reserve*(timeBits N:ℚ)⌉₊

theorem repeatLower (N : ℕ) : N.size+1≤repeats N := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_size.mpr
  have h : 2^N.size≤64*2^N.size := (Nat.le_mul_of_pos_left _ (by decide : 0<64))
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem capLower (r : ℚ) (hr : 0≤r) : ∀ᶠ N : ℕ in atTop,
    (N.size+1:ℝ)*exp ((337956/1000000)*H N)≤(rawCap r N:ℝ) := by
  have sc := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).2.eventually
    (lt_mem_nhds (by norm_num : (829999/1000000:ℝ)<83/100))
  have hb : (33796/83000:ℚ)≤high r := by
    unfold high
    have m := le_max_left internalLoss sourceLoss
    norm_num [internalLoss,sourceLoss,alpha,kappa,shrink,delta,theta] at m ⊢
    linarith only [hr]
  filter_upwards [sc,timeTop.eventually_ge_atTop 1] with N t H1
  have hp : 0<H N := by linarith only [H1]
  have tl : (829999/1000000:ℝ)*H N≤(timeBits N:ℝ)*log 2 := by
    have h : (829999/1000000:ℝ)<((timeBits N:ℝ)*log 2)/H N := by
      simpa only [timeBits,mainDegree,Nat.cast_mul] using t
    exact ((lt_div_iff₀ hp).mp h).le
  let k := ⌈high r*(timeBits N:ℚ)⌉₊
  have kq := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (timeBits N) : (0:ℚ)≤timeBits N)).trans
    (Nat.le_ceil (high r*(timeBits N:ℚ)))
  change (33796/83000:ℚ)*(timeBits N:ℚ)≤(k:ℚ) at kq
  have qq : (33796:ℚ)*(timeBits N:ℚ)≤(k:ℚ)*83000 := by linarith only [kq]
  have nn : 33796*timeBits N≤k*83000 := by exact_mod_cast qq
  have rr : (33796:ℝ)*(timeBits N:ℝ)≤(k:ℝ)*83000 := by exact_mod_cast nn
  have kr : (33796/83000:ℝ)*(timeBits N:ℝ)≤(k:ℝ) := by linarith only [rr]
  have kl := mul_le_mul_of_nonneg_right kr (log_nonneg (by norm_num : (1:ℝ)≤2))
  have pay : (337956/1000000)*H N≤(k:ℝ)*log 2 := by
    rw [mul_assoc] at kl
    linarith only [tl,kl,H1]
  have reps : N.size+1≤4096*(128*repeats N+repeats N) := by
    have z := repeatLower N
    omega
  have repsR : (N.size:ℝ)+1≤((4096*(128*repeats N+repeats N):ℕ):ℝ) := by exact_mod_cast reps
  have powR : exp ((337956/1000000)*H N)≤((2^k:ℕ):ℝ) := by
    apply (exp_le_exp.mpr pay).trans_eq
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    norm_cast
  exact (mul_le_mul repsR powR (exp_pos _).le (Nat.cast_nonneg _)).trans_eq (by simp only [rawCap,k,Nat.cast_mul])

theorem firstHit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (reserve : ℚ) (hr : 0≤reserve) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N →
    (∀l : ℕ,l.Prime → l≤roughCutoff N → ¬l∣N) →
    ∀ b : Polynomial (ZMod 2),b.Monic → Irreducible b → b.natDegree=n+2 →
    ∃ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      (∀Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),FifthOwnSource.anchor N n Q r b (f Q r)) ∧
      ∀ p,printedWindow N p →
        originalMean (fieldHeight N) (fun Q r => cappedAt (rawCap reserve N) N n p Q r (f Q r))≤
          exp (-(workScale N/200))+(D N)^(-3*B N)+exp (-((N.size:ℝ)+1)) := by
  apply cappedFromRate rh (337956/1000000) (rawCap reserve) _ (capLower reserve hr)
  apply pricedHitRate rh grh (419/1000000) (337534/1000000) (337956/1000000) (reference rh)
  · have price := FifthPrintedHitPrice.ownPointFloor rh (337534/1000000-5063/15000) (by norm_num)
    norm_num at price ⊢
    exact price
  · filter_upwards [timeTop.eventually_ge_atTop 100000000] with N H0
    let gain := ((337956/1000000:ℝ)-(419/1000000+337534/1000000))*H N
    have gainLarge : (192:ℝ)≤exp gain := by
      have h := add_one_le_exp gain
      dsimp only [gain] at h ⊢
      linarith only [h,H0]
    apply (mul_le_mul_of_nonneg_right gainLarge (exp_pos _).le).trans_eq
    rw [←exp_add]
    congr 1
    dsimp only [gain]
    ring

end FifthPrintedRawQuota

#print axioms FifthPrintedRawQuota.reference
#print axioms FifthPrintedRawQuota.capLower
#print axioms FifthPrintedRawQuota.firstHit
