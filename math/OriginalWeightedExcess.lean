module

public import GridDescent
public import Mathlib.Data.Nat.Size
public import ActualThinPairs
public import IntegerInputScales
public import InputDegreeScale

@[expose] public section

/-! Astra 6.2. The diagonal of a signed complete-band moment is paid after
weighting all bands. A band may have arbitrarily small reference mass. -/
noncomputable section
namespace OriginalWeightedExcess
open Finset FiniteExpectation OriginalFieldLaw MarkedRootEnergy JointDescent
open RootIncomingExcess DescendantRecurrence CommonFieldStep
open IncomingBandLaw FieldIncidences
open scoped BigOperators Classical Topology
variable {Ω E F J : Type*} [DecidableEq J]

def rationalPoints (M : Level E F J d) (q : ℕ) (j : J) (z : Tape E ℕ) : Finset Point :=
  (M.points j z.1).filter (fun v => v.2.Coprime q ∧ slope q v=z.2)

def bandValue (M : Level E F J d) (q : ℕ) (j : J) (z : Tape E ℕ) (v : Point) (x : F) :=
  ScalarPopulations.marked M.y (M.parents j) (fun _ => 1) (norm (M.form ⟨z.1,x⟩) v/q)

private theorem rootAtPositiveWeight (M : Level E F J d) (p : Law E) (c : E→Law F)
    {q : ℕ} (qp : 0<q) (z : Tape (Tape E ℕ) F) (hz : z∈(tapeLaw M p c q qp).support)
    (pos : 0<weight M c q z) : M.root q z.1.2 ⟨z.1.1,z.2⟩ := by
  let C := coeffAt c z.1
  let R := rootAt M q z.1
  have rwgt : 0<(q:ℝ)*C.prob R := pos
  have good : 0<C.prob R := pos_of_mul_pos_right rwgt (Nat.cast_nonneg q)
  have h := (mem_sigma.mp hz).2
  change z.2∈(conditioned C R).support at h
  rw [conditioned,dif_pos good] at h
  change z.2∈C.support.filter R at h
  exact (mem_filter.mp h).2

theorem rootedPoints (M : Level E F J d) (p : Law E) (c : E→Law F)
    {q : ℕ} (pr : q.Prime) (j : J) (z : Tape (Tape E ℕ) F)
    (hz : z∈(tapeLaw M p c q pr.pos).support) (pos : 0<weight M c q z) :
    incoming (M.form ⟨z.1.1,z.2⟩) (M.points j z.1.1) q z.1.2 = rationalPoints M q j z.1 := by
  letI : Fact q.Prime := ⟨pr⟩
  have R := rootAtPositiveWeight M p c pr.pos z hz pos
  ext v
  simp only [incoming,rationalPoints,mem_filter]
  constructor
  · exact fun ⟨hv,co,eq,_⟩ => ⟨hv,co,eq⟩
  · intro ⟨hv,co,eq⟩
    exact ⟨hv,co,eq,(rootAtSlope _ _ co).2 (eq.symm ▸ R)⟩

def integralPoint (v : Point) : ActualThinPairs.Point := ((v.1:ℤ),(v.2:ℤ))

/-- Integrate the signed point products on all original rational environments.
Root conditioning fixes the rational point set, while the same coefficient
variable still appears in both factors. -/
theorem bandGrid (M : Level E F J d) (p : Law E) (c : E→Law F)
    {q : ℕ} (pr : q.Prime) (j : J) (n G : ℕ) (Gp : 0<G)
    (r Q K V : Tape E ℕ→ℝ) (U : Tape E ℕ→Point→F→ℝ)
    {b A B ε τ h M₁ M₂ grid₂ : ℝ}
    (bz : 0≤b) (Az : 0≤A) (Bz : 0≤B) (ez : 0≤ε) (tz : 0≤τ) (hz : 0≤h) :
    let ν := residueEnv p q pr.pos
    let P := rationalPoints M q j
    let W := rootWeight M c q
    let C := rootLaw M c q
    let X := fun e v x => bandValue M q j e v x-U e v x
    let key := fun e v => ActualThinPairs.key G (r e) (Q e) (K e) (V e) (integralPoint v)
    (∀e∈ν.support,0<K e ∧ 0<V e ∧ 0≤Q e ∧ Q e≤K e) →
    (∀e∈ν.support,∀v∈P e,ActualThinPairs.Bounds (r e) (Q e) (K e) (V e) (integralPoint v)) →
    (∀e∈ν.support,W e≤h) →
    (∀e∈ν.support,0<W e → ∀v∈P e,(C e).mean (fun x => X e v x*X e v x)≤A*b) →
    (∀e∈ν.support,0<W e → ∀v∈P e,∀u∈P e,v≠u →
      16*(G:ℝ)<ActualThinPairs.angle n (integralPoint v) (integralPoint u) →
      (C e).mean (fun x => X e v x*X e u x)≤B*(b*b)+τ) →
    (∀e∈ν.support,0<W e → ∀v∈P e,∀u∈P e,v≠u →
      ActualThinPairs.angle n (integralPoint v) (integralPoint u)≤16*(G:ℝ) →
      (C e).mean (fun x => X e v x*X e u x)≤ε*(b*b)) →
    ν.mean (fun e => ((P e).card:ℝ))≤M₁ →
    ν.mean (fun e => ((P e).card:ℝ)^2)≤M₂ →
    ν.mean (fun e => ∑i∈RootGridPairs.grid G,(GridPointCounts.population (P e) (key e) i)^2)≤grid₂ →
    integral (tapeLaw M p c q pr.pos) (weight M c q)
      (fun z => (GridDescent.unweighted M q j z-∑v∈P z.1,U z.1 v z.2)^2) ≤
      h*((A*b)*M₁+((B*b^2+τ)*(13*(G:ℝ)))*grid₂+(ε*b^2)*M₂) := by
  intro ν P W C X key dimensions box flat diagonal near far first second cells
  let thin := fun e v => (P e).filter (fun u =>
    16*(G:ℝ)<ActualThinPairs.angle n (integralPoint v) (integralPoint u))
  have weights (e) (he : e∈ν.support) : 0≤W e ∧ W e≤h :=
    ⟨nonnegativeDensity _ _ (Nat.cast_nonneg q) _,flat e he⟩
  have cover (e) (he : e∈ν.support) (v) (hv : v∈P e) :
      key e v∈RootGridPairs.grid G :=
    (ActualThinPairs.position Gp (dimensions e he).1 (dimensions e he).2.1 (box e he v hv)).1
  have nearCell (e) (he : e∈ν.support) (v) (hv : v∈P e) (u) (hu : u∈P e)
      (edge : u∈thin e v) : RootGridPairs.near G (key e v) (key e u) := by
    let S := (P e).image integralPoint
    have geom (x) (hx : x∈S) : ActualThinPairs.Bounds (r e) (Q e) (K e) (V e) x := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact box e he t ht
    have close : integralPoint u∈ActualThinPairs.thin S n G (integralPoint v) :=
      mem_filter.mpr ⟨mem_image_of_mem _ hu,(mem_filter.mp edge).2⟩
    obtain ⟨kp,vp,q0,qK⟩ := dimensions e he
    exact ActualThinPairs.contained Gp kp vp q0 qK geom
      (mem_image_of_mem _ hv) (mem_image_of_mem _ hu) close
  have all := IntegratedGridResidual.integrated ν C W P key thin G Gp X bz Az Bz ez tz weights hz
    cover nearCell diagonal
    (fun e he pos v hv u hu ne close => near e he pos v hv u hu ne (mem_filter.mp close).2)
    (fun e he pos v hv u hu ne distant => far e he pos v hv u hu ne
      (le_of_not_gt (fun close => distant (mem_filter.mpr ⟨hu,close⟩)))) first second cells
  refine (Eq.le ?_).trans all
  apply (tapeLaw M p c q pr.pos).congr
  intro z hz'
  change weight M c q z*(GridDescent.unweighted M q j z-∑v∈P z.1,U z.1 v z.2)^2 =
    weight M c q z*(∑v∈P z.1,X z.1 v z.2)^2
  rcases (nonnegativeDensity (coeffAt c) (rootAt M q) (Nat.cast_nonneg q) z.1).eq_or_lt with zero | pos
  · have w0 : weight M c q z=0 := zero.symm
    simp only [w0,zero_mul]
  · have setEq := rootedPoints M p c pr j z hz' pos
    have value : GridDescent.unweighted M q j z=∑v∈P z.1,bandValue M q j z.1 v z.2 := by
      unfold GridDescent.unweighted unitBand
      rw [setEq]
      rfl
    rw [value,←sum_sub_distrib]

/-- Convert uniform point prices and original rational grid moments into the
linear diagonal and quadratic off-diagonal prices used by the weighted debit. -/
theorem bandGridPrice {H m b A B ε τ h M₁ M₂ grid₂ E W G : ℝ}
    (H0 : 0≤H) (b0 : 0≤b) (A0 : 0≤A) (B0 : 0≤B) (ε0 : 0≤ε) (τ0 : 0≤τ)
    (m₁0 : 0≤M₁) (m₂0 : 0≤M₂) (g0 : 0≤grid₂) (gp : 0<G)
    (A1 : A≤H) (B1 : B≤H) (ε1 : ε≤W) (τ1 : τ≤b^2) (h1 : h≤H)
    (first : M₁≤H*m) (second : M₂≤H*m^2) (grid : grid₂≤H*m^2*(1/G^2+E)) :
    h*((A*b)*M₁+((B*b^2+τ)*(13*G))*grid₂+(ε*b^2)*M₂) ≤
      (H^3*m)*b+(13*H^2*(H+1)*(1/G+G*E)+H^2*W)*(m*b)^2 := by
  have diag := mul_le_mul (mul_le_mul_of_nonneg_right A1 b0) first m₁0 (mul_nonneg H0 b0)
  have point := add_le_add (mul_le_mul_of_nonneg_right B1 (sq_nonneg b)) τ1
  have near := mul_le_mul (mul_le_mul_of_nonneg_right point (by positivity : 0≤13*G)) grid g0
    (by positivity : 0≤(H*b^2+b^2)*(13*G))
  have far := mul_le_mul (mul_le_mul_of_nonneg_right ε1 (sq_nonneg b)) second m₂0
    (mul_nonneg (ε0.trans ε1) (sq_nonneg b))
  have raw : 0≤(A*b)*M₁+((B*b^2+τ)*(13*G))*grid₂+(ε*b^2)*M₂ := by positivity
  have all := add_le_add (add_le_add diag near) far
  have result := mul_le_mul_of_nonneg_left all H0
  apply (mul_le_mul_of_nonneg_right h1 raw).trans (result.trans_eq ?_)
  field_simp [gp.ne']
  ring

open Filter Real IntegerInputScales

def meshExponent (N : ℕ) : ℝ := (D N)^(1/6:ℝ)*(lam N)^2
def squareMesh (N : ℕ) : ℕ := ⌈exp (meshExponent N)⌉₊

/-- The printed grid is simultaneously much finer than every inverse power
of the score reserve and much coarser than the rational exponential margin. -/
theorem meshPrices (a t c : ℝ) (az : 0≤a) (tz : 0≤t) (cp : 0<c) :
    ∀ᶠ N : ℕ in atTop,
      0<squareMesh N ∧ 1/(squareMesh N:ℝ)≤(D N)^(-(a*B N+t)) ∧
      (squareMesh N:ℝ)*exp (-c*H N)≤(D N)^(-(a*B N+t)) := by
  have five := Dtop.eventually (TiltedLimits.polylog 1 5 (by norm_num : (0:ℝ)<1/6))
  have one := Dtop.eventually (TiltedLimits.polylog (6/c) 1 (by norm_num : (0:ℝ)<1/6))
  filter_upwards [five,one,geometry,bits,Ltop.eventually_ge_atTop (512*a+t+1)] with
    N fifth first geo bnd lg
  let D₀ := D N
  let L₀ := L N
  let x := meshExponent N
  let d := D₀^(1/6:ℝ)
  have dp : 0<D₀ := zero_lt_one.trans_le geo.1
  have L1 : 1≤L₀ := by linarith only [lg,mul_nonneg (by norm_num : (0:ℝ)≤512) az,tz]
  have lz : 0≤L₀ := zero_le_one.trans L1
  have l1 : 1≤lam N := geo.2.1
  have d1 : 1≤d := one_le_rpow geo.1 (by norm_num)
  have lam2 : 1≤(lam N)^2 := one_le_pow₀ (n := 2) l1
  have x1 : 1≤x := by
    change 1≤d*(lam N)^2
    simpa only [one_mul] using mul_le_mul d1 lam2 zero_le_one (zero_le_one.trans d1)
  have logD : log D₀≤L₀ := log_le_log dp (by nlinarith only [dp.le])
  have logD0 : 0≤log D₀ := log_nonneg geo.1
  have dL5 : L₀^5≤d := by
    simp only [one_mul] at fifth
    apply le_trans _ fifth
    apply pow_le_pow_left₀ lz
    exact log_le_log (mul_pos (by norm_num) dp) (by nlinarith only [dp.le])
  have fact : (a*B N+t)*log D₀≤x := by
    have p := mul_le_mul_of_nonneg_left bnd az
    have cap := mul_le_mul (add_le_add_left p t) logD logD0 (by positivity : 0≤a*(512*L₀^3)+t)
    have s := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) L1) tz
    have tcap : (a*(512*L₀^3)+t)*L₀≤(512*a+t)*L₀^4 := by
      have aux := mul_le_mul_of_nonneg_right s lz
      linarith only [aux,show (a*(512*L₀^3)+t)*L₀=(512*a)*L₀^4+t*L₀ by ring,
        show (512*a+t)*L₀^4=(512*a)*L₀^4+(t*L₀^3)*L₀ by ring]
    have p5 : (512*a+t)*L₀^4≤L₀^5 := by
      have tmp := mul_le_mul_of_nonneg_right (show 512*a+t≤L₀ by linarith only [lg]) (pow_nonneg lz 4)
      exact tmp.trans_eq (by ring)
    have plus : d≤x := le_mul_of_one_le_right (zero_le_one.trans d1) lam2
    exact cap.trans (tcap.trans (p5.trans (dL5.trans plus)))
  have anglePrice : 3*x≤c*H N := by
    rw [pow_one] at first
    have scale : (6/c)*L₀≤d := by
      apply le_trans _ first
      exact mul_le_mul_of_nonneg_left
        (log_le_log (mul_pos (by norm_num) dp) (by nlinarith only [dp.le]))
        (div_nonneg (by norm_num) cp.le)
    have lower : (6:ℝ)*L₀≤d*c := by
      have h := mul_le_mul_of_nonneg_right scale cp.le
      rw [show (6/c)*L₀*c=6*L₀ by field_simp [cp.ne']] at h
      exact h
    have ge := geo.2.2.1
    have odds : 3*lam N≤c*d := by linarith only [lower,ge]
    have tmp := mul_le_mul_of_nonneg_right odds (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans l1))
    have H_eq : H N=d*d*lam N := by
      unfold H
      rw [show (1/3:ℝ)=1/6+1/6 by norm_num,rpow_add dp]
    rw [H_eq]
    change 3*(d*(lam N)^2)≤_
    simpa only [show 3*lam N*(d*lam N)=3*(d*(lam N)^2) by ring,
      show c*d*(d*lam N)=c*(d*d*lam N) by ring] using tmp
  have P : exp x≤(squareMesh N:ℝ) := Nat.le_ceil _
  have upper : (squareMesh N:ℝ)≤2*exp x := by
    have ceil := Nat.ceil_lt_add_one (show 0≤exp x from (exp_pos x).le)
    have e1 := one_le_exp_iff.mpr (zero_le_one.trans x1)
    exact ceil.le.trans (by linarith only [e1])
  have Gp : 0<(squareMesh N:ℝ) := (exp_pos x).trans_le P
  have dec : exp (-x)≤(D₀)^(-(a*B N+t)) := by
    rw [rpow_def_of_pos dp,exp_le_exp]
    linarith only [fact,show log D₀ * -(a*B N+t) = -((a*B N+t)*log D₀) by ring]
  refine ⟨Nat.cast_pos.mp Gp,?_,?_⟩
  · rw [exp_neg] at dec
    exact (one_div_le_one_div_of_le (exp_pos x) P).trans (by simpa only [one_div] using dec)
  · apply (mul_le_mul_of_nonneg_right upper (exp_pos _).le).trans
    have u : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have logBound : log 2+x+ -c*H N≤-x := by nlinarith only [u,x1,anglePrice]
    rw [show 2*exp x*exp (-c*H N)=exp (log 2+x+ -c*H N) by
      rw [exp_add,exp_add,exp_log (by norm_num)]]
    exact (exp_le_exp.mpr logBound).trans dec

theorem reserveTop : Tendsto B atTop atTop := by
  have nTop := InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop
  have rTop : Tendsto (fun N : ℕ => (N.size.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp nTop
  refine tendsto_atTop.mpr (fun t => ?_)
  filter_upwards [rTop.eventually_ge_atTop (max 0 t)] with N n
  change max (0:ℝ) t≤(N.size.size:ℝ) at n
  have n0 : 0≤(N.size.size:ℝ) := Nat.cast_nonneg _
  have n1 : 1≤10+(N.size.size:ℝ) := by linarith only [n0]
  have pow3 : 10+(N.size.size:ℝ)≤(10+(N.size.size:ℝ))^3 := by
    have h := le_mul_of_one_le_right (zero_le_one.trans n1) (one_le_pow₀ (n := 2) n1)
    exact h.trans_eq (by ring)
  exact (le_max_right 0 t).trans ((by linarith only [n] : max 0 t≤10+(N.size.size:ℝ)).trans pow3)

theorem offDiagonalPrice (C c : ℝ) (C0 : 0≤C) (cp : 0<c) :
    ∀ᶠ N : ℕ in atTop,
      let P := (D N)^C
      let G := (squareMesh N:ℝ)
      13*P^2*(P+1)*(1/G+G*exp (-c*H N))+P^2*(D N)^(-8*B N+C)≤(D N)^(-7*B N) := by
  filter_upwards [meshPrices 8 (3*C) c (by norm_num) (by positivity) cp,
    Dtop.eventually_ge_atTop 53,reserveTop.eventually_ge_atTop (3*C+1)] with N mesh d53 Bbig
  let D₀ := D N
  let G := (squareMesh N:ℝ)
  let P := D₀^C
  change 13*P^2*(P+1)*(1/G+G*exp (-c*H N))+P^2*D₀^(-8*B N+C)≤D₀^(-7*B N)
  have dp : 0<D₀ := by linarith only [d53]
  have d1 : 1≤D₀ := by linarith only [d53]
  have p1 : 1≤P := one_le_rpow d1 C0
  have nonnegative : 0≤1/G+G*exp (-c*H N) := by positivity
  have nearPrice : 13*P^2*(P+1)*(1/G+G*exp (-c*H N))≤52*D₀^(-8*B N) := by
    have p2 : P+1≤2*P := by linarith only [p1]
    have sq := mul_le_mul_of_nonneg_left p2 (by positivity : 0≤13*P^2)
    have total := add_le_add mesh.2.1 mesh.2.2
    have e : 13*P^2*(2*P)*(2*D₀^(-(8*B N+3*C)))=52*D₀^(-8*B N) := by
      have third : P^3=D₀^(3*C) := by
        dsimp only [P]
        rw [←Real.rpow_mul_natCast dp.le]
        congr 1
        push_cast
        ring
      rw [show 13*P^2*(2*P)*(2*D₀^(-(8*B N+3*C)))=
        52*(P^3*D₀^(-(8*B N+3*C))) by ring,third,←Real.rpow_add dp]
      congr 2
      ring
    exact (mul_le_mul_of_nonneg_right sq nonnegative).trans <|
      (mul_le_mul_of_nonneg_left
        (show 1/G+G*exp (-c*H N)≤2*D₀^(-(8*B N+3*C)) by linarith only [total])
        (by positivity : 0≤13*P^2*(2*P))).trans_eq e
  have farPrice : P^2*D₀^(-8*B N+C)=D₀^(-8*B N+3*C) := by
    dsimp only [P]
    rw [←Real.rpow_mul_natCast dp.le,←Real.rpow_add dp]
    congr 1
    push_cast
    ring
  have nearFar : D₀^(-8*B N)≤D₀^(-8*B N+3*C) := rpow_le_rpow_of_exponent_le d1
    (by linarith only [C0])
  have cap : 53*D₀^(-8*B N+3*C)≤D₀^(-7*B N) := by
    have gain := rpow_le_rpow_of_exponent_le d1
      (show 1+(-8*B N+3*C)≤-7*B N from by linarith only [Bbig])
    rw [rpow_add dp,rpow_one] at gain
    exact (mul_le_mul_of_nonneg_right d53 (rpow_nonneg dp.le _)).trans gain
  rw [farPrice]
  nlinarith only [nearPrice,nearFar,cap]

theorem diagonalSum (S : Finset J) (a b : J→ℝ) {δ : ℝ}
    (az : ∀j∈S,0≤a j) (bz : ∀j∈S,0≤b j) (dz : 0≤δ) :
    (∑j∈S,a j*Real.sqrt (δ*b j))≤
      Real.sqrt (δ*(∑j∈S,a j)*(∑j∈S,a j*b j)) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun j => Real.sqrt (δ*a j)) (fun j => Real.sqrt (a j*b j))
  have left (j) (hj : j∈S) :
      Real.sqrt (δ*a j)*Real.sqrt (a j*b j)=a j*Real.sqrt (δ*b j) := by
    rw [←Real.sqrt_mul (mul_nonneg dz (az j hj))]
    rw [show δ*a j*(a j*b j)=a j^2*(δ*b j) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (az j hj)]
  have first : (∑j∈S,(Real.sqrt (δ*a j))^2)=δ*(∑j∈S,a j) := by
    rw [mul_sum]
    exact sum_congr rfl (fun j hj => Real.sq_sqrt (mul_nonneg dz (az j hj)))
  have second : (∑j∈S,(Real.sqrt (a j*b j))^2)=∑j∈S,a j*b j :=
    sum_congr rfl (fun j hj => Real.sq_sqrt (mul_nonneg (az j hj) (bz j hj)))
  rw [sum_congr rfl left,first,second] at cs
  exact (Real.le_sqrt (sum_nonneg (fun j hj => mul_nonneg (az j hj) (Real.sqrt_nonneg _)))
    (mul_nonneg (mul_nonneg dz (sum_nonneg az))
      (sum_nonneg (fun j hj => mul_nonneg (az j hj) (bz j hj))))).2 cs

theorem energy (p : Law Ω) (w : Ω→ℝ) (S : Finset J) (a b : J→ℝ)
    (Z U : J→Ω→ℝ) (I H M : Ω→ℝ) {k n v σ δ : ℝ}
    (nz : ∀x∈p.support,0≤w x) (kz : 0≤k) (vz : 0≤v) (sz : 0≤σ) (dz : 0≤δ)
    (az : ∀j∈S,0≤a j) (bz : ∀j∈S,0≤b j)
    (dom : ∀x∈p.support,I x≤∑j∈S,a j*Z j x)
    (clip : ∀x∈p.support,∀j∈S,U j x≤k*b j*M x)
    (raw : ∀x∈p.support,M x≤n+|H x|)
    (population : integral p w (fun x => (H x)^2)≤v^2)
    (residual : ∀j∈S,integral p w (fun x => (Z j x-U j x)^2)≤δ*b j+(σ*b j)^2) :
    let A := ∑j∈S,a j*b j
    integral p w (fun x => (max (I x-k*A*n) 0)^2)≤
      (A*(k*v+σ)+Real.sqrt (δ*(∑j∈S,a j)*A))^2 := by
  intro A
  let B := fun j x => a j*|Z j x-U j x|
  let H' := fun x => (k*A)*|H x|
  let V := fun x => ∑j∈S,B j x
  let r := fun j => a j*(σ*b j+Real.sqrt (δ*b j))
  have Al : 0≤A := sum_nonneg (fun j hj => mul_nonneg (az j hj) (bz j hj))
  have Kz := mul_nonneg kz Al
  have enH : integral p w (fun x => (H' x)^2)≤((k*A)*v)^2 := by
    dsimp only [H']; rw [sqScale,mul_pow (k*A) v]; simp only [sq_abs]
    exact mul_le_mul_of_nonneg_left population (sq_nonneg _)
  have rn (j) (hj : j∈S) : 0≤r j :=
    mul_nonneg (az j hj) (add_nonneg (mul_nonneg sz (bz j hj)) (Real.sqrt_nonneg _))
  have per (j) (hj : j∈S) : integral p w (fun x => (B j x)^2)≤(r j)^2 := by
    dsimp only [B,r]
    rw [sqScale,mul_pow]
    simp only [sq_abs]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (residual j hj).trans
    have root := Real.sq_sqrt (mul_nonneg dz (bz j hj))
    have cross := mul_nonneg (mul_nonneg sz (bz j hj)) (Real.sqrt_nonneg (δ*b j))
    nlinarith only [root,cross]
  have enV := sqSum p w S B r nz rn per
  have Vprice : (∑j∈S,r j)≤A*σ+Real.sqrt (δ*(∑j∈S,a j)*A) := by
    have eq : (∑j∈S,r j)=A*σ+∑j∈S,a j*Real.sqrt (δ*b j) := by
      dsimp only [r,A]
      rw [sum_mul,←sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [eq]
    exact add_le_add_right (diagonalSum S a b az bz dz) _
  have all := sqAdd p w H' V nz (mul_nonneg Kz vz) (sum_nonneg rn) enH enV
  have perX (x) (hx : x∈p.support) : max (I x-k*A*n) 0≤H' x+V x := by
    have point (j) (hj : j∈S) : a j*Z j x≤(a j*b j)*(k*M x)+B j x := by
      have u := clip x hx j hj
      have z := le_abs_self (Z j x-U j x)
      have actual : Z j x≤k*b j*M x+|Z j x-U j x| := by linarith only [u,z]
      exact (mul_le_mul_of_nonneg_left actual (az j hj)).trans_eq (by dsimp [B]; ring)
    have sum := (dom x hx).trans (sum_le_sum point)
    rw [sum_add_distrib,←sum_mul] at sum
    have rM := mul_le_mul_of_nonneg_left (raw x hx) Kz
    apply max_le
    · change I x-k*A*n≤k*A*|H x|+∑j∈S,B j x
      change I x≤A*(k*M x)+∑j∈S,B j x at sum
      linarith only [sum,rM]
    · exact add_nonneg (mul_nonneg Kz (abs_nonneg _))
        (sum_nonneg (fun j hj => mul_nonneg (az j hj) (abs_nonneg _)))
  apply (MarkedRootEnergy.mono p w _ _ nz (fun x hx =>
    pow_le_pow_left₀ (le_max_right _ _) (perX x hx) 2)).trans
  exact all.trans (pow_le_pow_left₀ (add_nonneg (mul_nonneg Kz vz) (sum_nonneg rn))
    ((add_le_add_right Vprice _).trans_eq (by ring)) 2)

/-- The dependence on the rational population cancels in the diagonal term. -/
theorem diagonalPrice {q m δ A₀ A C₀ C₁ C₂ e : ℝ}
    (qp : 0<q) (mp : 0<m) (dz : 0≤δ) (az : 0≤A₀) (bz : 0≤A) (cz : 0≤C₀)
    (d : δ≤C₀*m) (a : A₀≤C₁*e/q) (b : A≤C₂/(q*m)) :
    Real.sqrt (δ*A₀*A)≤Real.sqrt (C₀*C₁*C₂*e)/q := by
  have ma := mul_le_mul d a az (mul_nonneg cz mp.le)
  have mab := mul_le_mul ma b bz (mul_nonneg (mul_nonneg cz mp.le) (az.trans a))
  have id : C₀*m*(C₁*e/q)*(C₂/(q*m))=(C₀*C₁*C₂*e)/q^2 := by
    field_simp [qp.ne',mp.ne']
  rw [id] at mab
  have h := Real.sqrt_le_sqrt mab
  have nonnegative : 0≤C₀*C₁*C₂*e := by
    rcases div_nonneg_iff.mp ((mul_nonneg (mul_nonneg dz az) bz).trans mab) with h | h
    · exact h.1
    · exact ((not_le_of_gt (sq_pos_of_pos qp)) h.2).elim
  rw [Real.sqrt_div nonnegative,Real.sqrt_sq qp.le] at h
  exact h

theorem exponentialReserve (a t c : ℝ) (az : 0≤a) (tz : 0≤t) (cp : 0<c) :
    ∀ᶠ N : ℕ in atTop, exp (-c*H N)≤(D N)^(-(a*B N+t)) := by
  filter_upwards [meshPrices a t c az tz cp] with N h
  have G1 : (1:ℝ)≤squareMesh N := Nat.one_le_cast.mpr h.1
  exact (le_mul_of_one_le_left (exp_pos _).le G1).trans h.2.2

/-- The scale for the original long recurrence, with a separate weighted
diagonal and no lower bound on an individual band mass. -/
theorem debitPrices (C c : ℝ) (C0 : 0≤C) (cp : 0<c) :
    ∀ᶠ N : ℕ in atTop,
      let P := (D N)^C
      let r := (D N)^(-(7*B N/2))
      ∀ q m A₀ A k n v σ δ : ℝ, 0<q → 0<m → 0≤A₀ → 0≤A → 0≤k → 0≤n →
        0≤v → 0≤σ → 0≤δ →
        A₀≤P*exp (-c*H N)/q → A≤P/(q*m) →
        k≤P → n≤P*m → v≤P*m*exp (-c*H N) → σ≤m*r → δ≤P^3*m →
        k*A*n≤P^3/q ∧
        A*(k*v+σ)+Real.sqrt (δ*A₀*A)≤(3*P^3*r)/q := by
  filter_upwards [exponentialReserve (7/2) 0 c (by norm_num) (by norm_num) cp,
    exponentialReserve (7/2) 0 (c/2) (by norm_num) (by norm_num) (half_pos cp), geometry] with
    N first second geom
  intro P r q m A₀ A k n v σ δ qp mp z₀ z₁ kz nz vz sz dz a₀ a kP nP vP sP dP
  have P1 : 1≤P := one_le_rpow geom.1 C0
  have P0 := zero_le_one.trans P1
  have rp : 0<r := rpow_pos_of_pos (zero_lt_one.trans_le geom.1) _
  have small : exp (-c*H N)≤r := first.trans_eq (by rw [add_zero]; congr 1; ring)
  have smaller : exp (-(c/2)*H N)≤r := second.trans_eq (by rw [add_zero]; congr 1; ring)
  have ap : 0≤P/(q*m) := div_nonneg P0 (mul_nonneg qp.le mp.le)
  have cap : k*A*n≤P^3/q := by
    have h := mul_le_mul (mul_le_mul kP a z₁ P0) nP nz (mul_nonneg P0 ap)
    exact h.trans_eq (by field_simp [qp.ne',mp.ne'] <;> ring)
  have count := mul_le_mul kP (vP.trans (mul_le_mul_of_nonneg_left small (mul_nonneg P0 mp.le))) vz P0
  have rad : A*(k*v+σ)≤2*P^3*r/q := by
    have int := add_le_add count sP
    have le := mul_le_mul a int (add_nonneg (mul_nonneg kz vz) sz) ap
    have p2 : 1≤P^2 := one_le_pow₀ (n := 2) P1
    have slack := mul_le_mul_of_nonneg_right p2 (mul_nonneg mp.le rp.le)
    apply le.trans
    have right : P*(P*m*r)+m*r≤2*P^2*(m*r) := by nlinarith only [slack]
    exact (mul_le_mul_of_nonneg_left right ap).trans_eq (by field_simp [qp.ne',mp.ne'] <;> ring)
  have dg := diagonalPrice qp mp dz z₀ z₁ (pow_nonneg P0 3) dP a₀ a
  have cmp : Real.sqrt (P^3*P*P*exp (-c*H N))≤P^3*r := by
    apply (Real.sqrt_le_left (mul_nonneg (pow_nonneg P0 3) rp.le)).2
    have e : exp (-c*H N)=(exp (-(c/2)*H N))^2 := by
      rw [pow_two,←exp_add]
      congr 1
      ring
    rw [e]
    have p6 := le_mul_of_one_le_right (pow_nonneg P0 5) P1
    have ppp : P^3*P*P≤(P^3)^2 := calc
      _ = P^5 := by ring
      _ ≤ P^5*P := p6
      _ = _ := by ring
    exact (mul_le_mul ppp (pow_le_pow_left₀ (exp_pos _).le smaller 2) (sq_nonneg _) (sq_nonneg _)).trans_eq
      (by ring)
  have da := dg.trans (div_le_div_of_nonneg_right cmp qp.le)
  exact ⟨cap,(add_le_add rad da).trans_eq (by ring)⟩

structure BandInputs (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (K err h : ℝ) where
  a : J→ℝ
  b : J→ℝ
  proxy : J→Tape (Tape E ℕ) F→ℝ
  population : Tape E ℕ→ℝ
  H : Tape E ℕ→ℝ
  k : ℝ
  n : ℝ
  v : ℝ
  σ : ℝ
  δ : ℝ
  kz : 0≤k
  vz : 0≤v
  sz : 0≤σ
  dz : 0≤δ
  az : ∀j∈M.bands,0≤a j
  bz : ∀j∈M.bands,0≤b j
  octave : ∀j∈M.bands,∀l∈M.parents j,1/(M.T j*M.c j l)≤a j
  clip : ∀z∈(tapeLaw M p c q qp).support,∀j∈M.bands,proxy j z≤k*b j*population z.1
  raw : ∀z∈(residueEnv p q qp).support,population z≤n+|H z|
  flat : ∀z∈(residueEnv p q qp).support,rootWeight M c q z≤h
  rationalEnergy : integral (tapeLaw M p c q qp) (weight M c q) (fun z => (H z.1)^2)≤v^2
  bandResidual : ∀j∈M.bands,integral (tapeLaw M p c q qp) (weight M c q)
    (fun z => (GridDescent.unweighted M q j z-proxy j z)^2)≤δ*b j+(σ*b j)^2
  price : k*(∑j∈M.bands,a j*b j)*n≤K/q
  errorPrice : let A := ∑j∈M.bands,a j*b j
    A*(k*v+σ)+Real.sqrt (δ*(∑j∈M.bands,a j)*A)≤err/q

/-- Selection acts on the original joint field tape, with all rational environments
and the true marked root event counted in the mass. -/
theorem atPrime (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (B : ℕ→Tape E F→Prop) {K err h : ℝ} (ep : 0≤err)
    (a : BandInputs M p c q qp K err h) :
    let bad := ∑s∈range q,(joint p c).prob (fun z => M.root q s z ∧ B s z)
    (∑s∈range q,(joint p c).mean (keep (fun z => M.root q s z ∧ B s z) (M.incoming q s))) ≤
      (K/q)*bad+(Real.sqrt h*err)/q := by
  intro mass
  let P := tapeLaw M p c q qp
  let w := weight M c q
  let I := observe (M.incoming q)
  let A := ∑j∈M.bands,a.a j*a.b j
  have az : 0≤A := sum_nonneg (fun j hj => mul_nonneg (a.az j hj) (a.bz j hj))
  have wz (z) (_ : z∈P.support) : 0≤w z := nonnegativeDensity _ _ (Nat.cast_nonneg q) _
  have mem (z) (hz : z∈P.support) : z.1∈(residueEnv p q qp).support := (mem_sigma.mp hz).1
  have score (z) (_ : z∈P.support) : I z≤∑j∈M.bands,a.a j*GridDescent.unweighted M q j z :=
    sum_le_sum (fun j hj => bandUpper _ _ _ _ _ _ _ _ (a.octave j hj))
  have en := energy P w M.bands a.a a.b (GridDescent.unweighted M q) a.proxy I (fun z => a.H z.1)
    (fun z => a.population z.1) wz a.kz a.vz a.sz a.dz a.az a.bz score a.clip
    (fun z hz => a.raw z.1 (mem z hz)) a.rationalEnergy a.bandResidual
  have cut : integral P w (fun x => (max (I x-K/q) 0)^2)≤(err/q)^2 := by
    apply (MarkedRootEnergy.mono P w _ _ wz (fun x _ =>
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right (0:ℝ) (sub_le_sub_left a.price (I x))) 2)).trans
    exact en.trans (pow_le_pow_left₀ (add_nonneg
      (mul_nonneg az (add_nonneg (mul_nonneg a.kz a.vz) a.sz)) (Real.sqrt_nonneg _)) a.errorPrice 2)
  have selected := selectionAtPrime M p c q qp B (div_nonneg ep (Nat.cast_nonneg _)) cut
  let chi := fun (s : ℕ) (z : Tape E F) => if B s z then (1:ℝ) else 0
  have ch (s) : keep (M.root q s) (chi s) = fun z => if M.root q s z ∧ B s z then 1 else 0 := by
    funext z; by_cases r : M.root q s z <;> by_cases b : B s z <;> simp [keep,chi,r,b]
  have ident := disintegrate M p c q qp chi
  simp only [ch] at ident
  have massEq : mass=integral P w (observe chi) := by
    apply Eq.trans _ ident.symm
    apply sum_congr rfl; intro s _
    apply (joint p c).congr; intro z _
    by_cases b : M.root q s z ∧ B s z <;> simp [b]
  have massBound : mass≤h := by
    apply massEq.le.trans
    apply (P.mono (g := fun _ => h) _).trans_eq (P.mean_const h)
    intro z hz
    have flat : w z≤h := a.flat z.1 (mem z hz)
    have hz' := (wz z hz).trans flat
    by_cases good : B z.1.2 ⟨z.1.1,z.2⟩ <;> simp [observe,chi,good,flat,hz']
  apply selected.trans
  apply add_le_add_right
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt massBound) ep) (Nat.cast_nonneg _)

theorem debit (M : Level E F J d) (p : Law E) (c : E→Law F) (Q : Finset ℕ)
    (prime : ∀q∈Q,q.Prime) (B : ℕ→ℕ→Tape E F→Prop) (O : J→ℕ→ℕ→Tape E F→Prop)
    {K err h c₀ : ℝ} (ep : 0≤err) (pos : 0<c₀)
    (ref : ∀z∈(joint p c).support,∀j∈M.bands,∀l∈M.parents j,∀t∈range l,M.root l t z →
      ¬O j l t z → c₀*(M.T j*M.c j l/l)≤M.μ c j l t z.1)
    (data : ∀q,(hq : q∈Q) → BandInputs M p c q (prime q hq).pos K err h) :
    (joint p c).mean (fun z => ∑j∈M.bands,activeBand M c O Q B j z)≤
    (joint p c).mean (fun z => ∑j∈M.bands,ownBand M c O j z)+
    (4/c₀)*(K*mass M p c Q B+(Real.sqrt h*err)*(∑q∈Q,1/(q:ℝ))) := by
  apply integrate (joint p c) M.bands Q (activeBand M c O Q B) (ownBand M c O) M.root B M.test
    (show 0≤4/c₀ by positivity)
  · intro z hz j hj
    exact M.perBand c j hj z Q prime B O pos (ref z hz j hj)
  · intro q hq
    exact atPrime M p c q (prime q hq).pos (B q) ep (data q hq)

theorem reserveLower : ∀ᶠ N : ℕ in atTop, (lam N)^3≤B N := by
  filter_upwards [geometry,eventually_ge_atTop (4:ℕ)] with N geo n4
  have np : 0<N := by omega
  have npos : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have l0 : 0≤lam N := zero_le_one.trans geo.2.1
  have lp : 0<log (N:ℝ) := log_pos npos
  have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have a (m : ℕ) (mp : 0<m) : log (m:ℝ)≤m.size := by
    have h := log_le_log (Nat.cast_pos.mpr mp : (0:ℝ)<m)
      (show (m:ℝ)≤(2:ℝ)^m.size by exact_mod_cast (Nat.lt_size_self m).le)
    rw [log_pow] at h
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg m.size))
  have s : log (N:ℝ)≤N.size := a N np
  have t : lam N≤log (N.size:ℝ) := log_le_log lp s
  have h := t.trans (a N.size (Nat.size_pos.mpr np))
  exact pow_le_pow_left₀ l0 (by linarith only [h] : lam N≤10+(N.size.size:ℝ)) 3

/-- The original depth may grow with the input. A fixed polynomial loss per
level still leaves the printed inverse-D reserve. -/
theorem originalDepth (C K c : ℝ) (C0 : 0≤C) (K0 : 0≤K) (cp : 0<c) :
    ∀ᶠ N : ℕ in atTop,∀ (J : ℕ),0<J → (J:ℝ)≤C*lam N →
    ∀ E : ℕ→ℝ,E J=0 →
      (∀i<J,E i≤(D N)^K*(E (i+1)+
        ((D N)^(-(3*B N/2))+exp (-(c*H N/2))+exp (-(c*H N))))) →
      E 0≤(D N)^(-B N) := by
  filter_upwards [geometry,reserveLower, exponentialReserve 3 0 c (by norm_num) (by norm_num) cp,
    Dtop.eventually_ge_atTop (exp 1),lamTop.eventually_ge_atTop (2*C*(3+K)+1)] with
    N g Bl rare dbig lb
  intro J jp depth E terminal step
  let s := (D N)^(-(3*B N/2))+exp (-(c*H N/2))+exp (-(c*H N))
  have sz : 0≤s := add_nonneg (add_nonneg
    (rpow_nonneg (zero_le_one.trans g.1) _) (exp_pos _).le) (exp_pos _).le
  have dp : 0<D N := zero_lt_one.trans_le g.1
  have log1 : 1≤log (D N) := by
    have h := log_le_log (exp_pos 1) dbig
    rwa [log_exp] at h
  have cH : 3*B N*log (D N)≤c*H N := by
    rw [add_zero,rpow_def_of_pos dp,exp_le_exp] at rare
    linarith only [rare,show log (D N)*-(3*B N)=-(3*B N*log (D N)) by ring]
  have cH' : 3*B N*log (D N)/2≤c*H N := by
    have B0 : 0≤B N := by unfold B; positivity
    have nonnegative : 0≤3*B N*log (D N) :=
      mul_nonneg (mul_nonneg (by norm_num) B0) (log_nonneg g.1)
    linarith only [cH,nonnegative]
  have growth : log (3*(J:ℝ))+(J:ℝ)*K*log (D N)≤B N*log (D N)/2 := by
    have Jp : 0<(J:ℝ) := Nat.cast_pos.mpr jp
    have logJ : log (3*(J:ℝ))≤3*(J:ℝ) := by
      have h := log_le_sub_one_of_pos (mul_pos (by norm_num) Jp : 0<3*(J:ℝ))
      linarith only [h]
    have Jlog : 3*(J:ℝ)≤3*(J:ℝ)*log (D N) :=
      le_mul_of_one_le_right (by positivity) log1
    have c0 : 0≤2*C*(3+K) := by positivity
    have l1 := g.2.1
    have bonus : 2*C*(3+K)≤(lam N)^2 := by nlinarith only [lb,c0,sq_nonneg (lam N-1)]
    have b := (mul_le_mul_of_nonneg_right bonus (zero_le_one.trans l1)).trans
      (show (lam N)^2*lam N≤B N by simpa only [←pow_succ] using Bl)
    have Jcap := mul_le_mul_of_nonneg_right depth (by positivity : 0≤3+K)
    have q := mul_le_mul_of_nonneg_right Jcap (log_nonneg g.1)
    have gain := mul_le_mul_of_nonneg_right b (log_nonneg g.1)
    nlinarith only [logJ,Jlog,q,gain]
  have iterate := JointDescent.iterate E J (one_le_rpow g.1 K0) sz terminal
    (fun i hi => by simpa only [s,←add_assoc] using step i hi) 0 (Nat.zero_le J)
  rw [Nat.sub_zero] at iterate
  exact iterate.trans (JointDescent.budget dp jp cH cH' growth)

end OriginalWeightedExcess
#print axioms OriginalWeightedExcess.rootedPoints
#print axioms OriginalWeightedExcess.bandGrid
#print axioms OriginalWeightedExcess.meshPrices
#print axioms OriginalWeightedExcess.offDiagonalPrice
#print axioms OriginalWeightedExcess.energy
#print axioms OriginalWeightedExcess.diagonalPrice
#print axioms OriginalWeightedExcess.debitPrices
#print axioms OriginalWeightedExcess.atPrime
#print axioms OriginalWeightedExcess.debit
#print axioms OriginalWeightedExcess.originalDepth
