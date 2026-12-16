module

public import ShortDescent
public import ShortScorePhysicalWidth

@[expose] public section

/-! Astra 6.2. A deterministic bound on the center from the centered
coefficient digits and binary parity correction of the actual base form. -/
noncomputable section
namespace FifthBaseCenter
set_option maxRecDepth 2500
open Filter Real Finset IntegerInputScales FifthWindowCase
open scoped Topology BigOperators

def homogeneous {R : Type*} [CommSemiring R] (c : ℕ → R) (d : ℕ) (a b : R) : R :=
  ∑ j∈range (d+1),c j*a^j*b^(d-j)

private theorem extend {R : Type*} [CommSemiring R] (c : ℕ → R) (d : ℕ) (a b : R) :
    homogeneous c (d+1) a b=homogeneous c d a b*b+c (d+1)*a^(d+1) := by
  unfold homogeneous
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
  apply congrArg (fun z => z+c (d+1)*a^(d+1))
  apply sum_congr rfl
  intro j hj
  have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have shift : d+1-j=(d-j)+1 := by omega
  rw [shift,pow_succ]
  ring

/-- The successive exact quotients in the centered-digit algorithm. The
remaining integer before digit `j+1` is `R (j+1)`. -/
theorem anchorFromDigits (c R : ℕ → ℤ) (d : ℕ) (r Q N : ℤ)
    (start : R 0=c 0) (finish : R d=N)
    (digit : ∀ j<d,R j*Q+c (j+1)*r^(j+1)=R (j+1)) : homogeneous c d r Q=N := by
  have invariant : ∀ j≤d, homogeneous c j r Q=R j := by
    intro j
    induction j with
    | zero => intro _;simp [homogeneous,start]
    | succ j ih =>
      intro hj
      rw [extend,ih (by omega)]
      exact digit j (by omega)
  exact (invariant d le_rfl).trans finish

private theorem normalized (c : ℕ → ℝ) (d : ℕ) (a b : ℝ) (b0 : b≠0) :
    homogeneous c d a b=b^d*(∑ j∈range (d+1),c j*(a/b)^j) := by
  rw [homogeneous,mul_sum]
  apply sum_congr rfl
  intro j hj
  have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have pd : b^d=b^(d-j)*b^j := by rw [←pow_add,Nat.sub_add_cancel jle]
  rw [div_pow,pd]
  field_simp [b0]

theorem castHom (c : ℕ → ℤ) (d : ℕ) (a b : ℤ) :
    ((homogeneous c d a b:ℤ):ℝ)=homogeneous (fun j => (c j:ℝ)) d (a:ℝ) (b:ℝ) := by
  simp only [homogeneous,Int.cast_sum,Int.cast_mul,Int.cast_pow]

/-- The tail digit is controlled by the exact rational-root identity,
while all other digits have the centered residue bound. -/
theorem initialHeight (c : ℕ → ℤ) (d N r Q M : ℕ) (qp : 0<Q) (rq : r≤Q) (QM : Q≤M)
    (rootPrice : (N:ℝ)/(Q:ℝ)^d≤M)
    (anchor : homogeneous c d (r:ℤ) (Q:ℤ)=N)
    (center : ∀ j : ℕ, 0<j → j≤d → |(c j:ℝ)|≤(Q:ℝ)/2) :
    ∀ j≤d, |(c j:ℝ)|≤((d:ℝ)+1)*M := by
  have q0 : 0<(Q:ℝ) := Nat.cast_pos.mpr qp
  have qm : (Q:ℝ)≤M := Nat.cast_le.mpr QM
  have m0 := zero_le_one.trans (show (1:ℝ)≤M by exact_mod_cast qp.trans_le QM)
  let s := (r:ℝ)/Q
  have s0 : 0≤s := div_nonneg (Nat.cast_nonneg _) q0.le
  have s1 : s≤1 := (div_le_one q0).mpr (Nat.cast_le.mpr rq)
  have eq := congrArg (fun i : ℤ => (i:ℝ)) anchor
  change ((homogeneous c d (r:ℤ) (Q:ℤ):ℤ):ℝ)=((N:ℤ):ℝ) at eq
  rw [castHom,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,normalized _ _ _ _ q0.ne'] at eq
  change (Q:ℝ)^d*(∑ j∈range (d+1), (c j:ℝ)*s^j)=(N:ℝ) at eq
  rw [sum_range_succ',pow_zero,mul_one] at eq
  let U := ∑ j∈range d,(c (j+1):ℝ)*s^(j+1)
  have qd : 0<(Q:ℝ)^d := pow_pos q0 d
  have e : (c 0:ℝ)=(N:ℝ)/(Q:ℝ)^d-U := by
    have l := (eq_div_iff qd.ne').mpr (show (U+(c 0:ℝ))*(Q:ℝ)^d=N by linarith only [eq])
    linarith only [l]
  have us : |U|≤(d:ℝ)*((Q:ℝ)/2) := by
    dsimp only [U]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have b : ∀ j∈range d, |(c (j+1):ℝ)*s^(j+1)|≤(Q:ℝ)/2 := by
      intro j hj
      rw [abs_mul,abs_of_nonneg (pow_nonneg s0 _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (n := _) s0 s1)).trans
        (center _ (by omega) (Nat.succ_le_of_lt (mem_range.mp hj)))
    exact (sum_le_sum b).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
  intro j jd
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · rw [e]
    have b := abs_sub_le ((N:ℝ)/(Q:ℝ)^d) 0 U
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) qd.le)] at b
    have c := mul_le_mul_of_nonneg_left qm (Nat.cast_nonneg d)
    nlinarith only [b,rootPrice,us,c,mul_nonneg (Nat.cast_nonneg d) m0]
  · have r := center j jp jd
    nlinarith only [r,qm,mul_nonneg (Nat.cast_nonneg d) m0,m0]

def corrected (Q r : ℕ) (c e : ℕ → ℤ) (j : ℕ) : ℤ :=
  c j+(Q:ℤ)*(if j=0 then 0 else e (j-1))-(r:ℤ)*e j

theorem parityHeight (c e : ℕ → ℤ) (d N r Q M : ℕ) (qp : 0<Q) (rq : r≤Q) (QM : Q≤M)
    (rootPrice : (N:ℝ)/(Q:ℝ)^d≤M) (anchor : homogeneous c d (r:ℤ) (Q:ℤ)=N)
    (center : ∀ j : ℕ, 0<j → j≤d → |(c j:ℝ)|≤(Q:ℝ)/2) (bits : ∀ j, 0≤e j ∧ e j≤1) :
    ∀ j≤d, |(corrected Q r c e j:ℝ)|≤((d:ℝ)+3)*M := by
  have initial := initialHeight c d N r Q M qp rq QM rootPrice anchor center
  have bound (j) : |(e j:ℝ)|≤1 := by
    obtain ⟨a,b⟩ := bits j
    rw [abs_of_nonneg (by exact_mod_cast a)]
    exact_mod_cast b
  intro j jd
  let e' := if j=0 then (0:ℤ) else e (j-1)
  have eBound : |(e':ℝ)|≤1 := by
    dsimp only [e'];split
    · norm_num
    · exact bound _
  have whole := abs_sub_le ((c j:ℝ)+Q*(e':ℝ)) 0 (r*(e j:ℝ))
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ)≤r)] at whole
  have sum := abs_add_le (c j:ℝ) (Q*(e':ℝ))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ)≤Q)] at sum
  have v := mul_le_mul_of_nonneg_left eBound (Nat.cast_nonneg Q)
  have w := mul_le_mul_of_nonneg_left (bound j) (Nat.cast_nonneg r)
  have rq' : (r:ℝ)≤Q := by exact_mod_cast rq
  have Qm' : (Q:ℝ)≤M := by exact_mod_cast QM
  change |((c j+(Q:ℤ)*e'-(r:ℤ)*e j:ℤ):ℝ)|≤_
  push_cast
  nlinarith only [whole,sum,v,w,initial j jd,rq',Qm']

private theorem sourceScales : ∀ᶠ N : ℕ in atTop,
    mainDegree N≤N.size ∧ 3≤N.size ∧ 2^mainDegree N≤ShortScorePhysicalWidth.fieldM N := by
  have deg := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [deg,geometry,InputDegreeScale.sizeTop.eventually_ge_atTop 3,eventually_gt_atTop (0:ℕ)] with N below geo n3 np
  let d := mainDegree N
  let s := (D N)^(1/3:ℝ)
  have d3 : 3≤d := (ActualFieldDegree.rounding _).2.1
  have dr : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega : 0<d)
  have Dp := zero_lt_one.trans_le geo.1
  have np' : 0<(N:ℝ) := Nat.cast_pos.mpr np
  have sp : 0<s := rpow_pos_of_pos Dp _
  have dU : (d:ℝ)≤s := ((div_lt_one sp).mp below).le
  have logN_eq : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne'
  have Dlog : D N≤log (N:ℝ) := (le_mul_of_one_le_right Dp.le geo.2.1).trans_eq logN_eq
  have sLe : s≤D N := by
    calc
      s ≤ (D N)^(1:ℝ) := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
      _ = D N := rpow_one _
  have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ln : log (N:ℝ)≤N.size := (InputDegreeScale.disparity N np).1.trans
    (by have p := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg N.size);linarith only [p])
  have dsize := dU.trans (sLe.trans (Dlog.trans ln))
  have sq : s^2=(D N)^(2/3:ℝ) := by dsimp only [s];rw [←rpow_natCast,←rpow_mul Dp.le];norm_num
  have squareD : (d:ℝ)^2≤D N := by
    calc
      (d:ℝ)^2 ≤ s^2 := pow_le_pow_left₀ dr.le dU 2
      _ = (D N)^(2/3:ℝ) := sq
      _ ≤ (D N)^(1:ℝ) := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
      _ = D N := rpow_one _
  have aux : (d:ℝ)*log 2≤log (N:ℝ)/d := by
    apply (le_div_iff₀ dr).mpr
    have h := mul_le_mul_of_nonneg_left log2 (sq_nonneg (d:ℝ))
    nlinarith only [h,squareD,Dlog]
  have root : ((2^d:ℕ):ℝ)≤(N:ℝ)^(1/(d:ℝ)) := by
    have twoPos : 0<((2^d:ℕ):ℝ) := by simp only [Nat.cast_pow,Nat.cast_ofNat];positivity
    apply (log_le_log_iff twoPos (rpow_pos_of_pos np' _)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,log_rpow np',one_div_mul_eq_div]
    exact aux
  exact ⟨by exact_mod_cast dsize,n3,Nat.le_floor root⟩

/-- At the sampled prime interval the terminal centered digit incurs
at most one additional multiple of `M_f` in the height bound. -/
theorem sampledPrice : ∀ᶠ N : ℕ in atTop,∀ Q : ℕ,0<Q → 3*ShortScorePhysicalWidth.fieldM N<4*Q →
    (N:ℝ)/(Q:ℝ)^mainDegree N≤ShortScorePhysicalWidth.fieldM N := by
  filter_upwards [sourceScales,eventually_gt_atTop (0:ℕ)] with N size np
  intro Q qp lower
  let d := mainDegree N
  let M := ShortScorePhysicalWidth.fieldM N
  let Z := (N:ℝ)^(1/(d:ℝ))
  have d3 : 3≤d := (ActualFieldDegree.rounding _).2.1
  have dr : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega : 0<d)
  have qr : 0<(Q:ℝ) := Nat.cast_pos.mpr qp
  have zr : 0<Z := rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have fq := Nat.lt_floor_add_one Z
  change Z<(M:ℝ)+1 at fq
  have mQ : (M:ℝ)+1≤2*Q := by exact_mod_cast (by change 3*M<4*Q at lower; omega : M+1≤2*Q)
  have Zpow : Z^d=N := by
    rw [←rpow_natCast]
    dsimp only [Z]
    rw [←rpow_mul (Nat.cast_nonneg N),one_div_mul_cancel dr.ne',rpow_one]
  have price := pow_le_pow_left₀ zr.le (fq.le.trans mQ) d
  rw [Zpow,mul_pow] at price
  have power : (2:ℝ)^d≤M := by exact_mod_cast size.2.2
  exact (div_le_iff₀ (pow_pos qr d)).mpr (price.trans (mul_le_mul_of_nonneg_right power (pow_nonneg qr.le _)))

theorem boxValue (c : ℕ → ℤ) (d : ℕ) (a b B : ℝ) (bp : 0<b) (slope : |a|≤b)
    (height : ∀ j≤d, |(c j:ℝ)|≤B) :
    |homogeneous (fun j => (c j:ℝ)) d a b|≤((d:ℝ)+1)*B*b^d := by
  have B0 := (abs_nonneg (c 0:ℝ)).trans (height 0 (Nat.zero_le d))
  unfold homogeneous
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have mono (j) (hj : j∈range (d+1)) : |(c j:ℝ)*a^j*b^(d-j)|≤B*b^d := by
    have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (pow_pos bp _)]
    have step := mul_le_mul (height j jle) (pow_le_pow_left₀ (abs_nonneg a) slope j) (pow_nonneg (abs_nonneg a) _) B0
    calc
      |(c j:ℝ)| * |a|^j*b^(d-j) ≤ B*b^j*b^(d-j) :=
        mul_le_mul_of_nonneg_right step (pow_nonneg bp.le (d-j))
      _ = B*b^d := by rw [mul_assoc,←pow_add,Nat.add_comm j (d-j),Nat.sub_add_cancel jle]
  apply (sum_le_sum mono).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  ring

private theorem rowOne {d : ℕ} (dp : 0<d) (t : ℝ) : 1≤‖EvaluationPlane.row d t‖ := by
  let j : Fin d := ⟨0,dp⟩
  have p := Finset.single_le_sum (f:=fun i : Fin d => ‖EvaluationPlane.row d t i‖^2)
    (fun i _ => sq_nonneg ‖EvaluationPlane.row d t i‖) (Finset.mem_univ j)
  have eq : ‖EvaluationPlane.row d t j‖^2=1 := by rw [EvaluationPlane.row_apply];simp [j]
  change ‖EvaluationPlane.row d t j‖^2≤∑i : Fin d,‖EvaluationPlane.row d t i‖^2 at p
  rw [eq] at p
  rw [PiLp.norm_eq_of_L2]
  simpa only [sqrt_one] using sqrt_le_sqrt p

private theorem samplerPrice {N : ℕ} (degree : mainDegree N≤N.size) (large : 3≤N.size) :
    8*((mainDegree N:ℝ)+1)*((mainDegree N:ℝ)+3)≤ShortScorePhysicalWidth.sigma N := by
  have d : (mainDegree N:ℝ)≤N.size := Nat.cast_le.mpr degree
  have n3 : (3:ℝ)≤N.size := by exact_mod_cast large
  have n0 : 0≤(N.size:ℝ) := Nat.cast_nonneg _
  have V1 : (1:ℝ)≤parentV N := by
    exact_mod_cast (show 1≤parentV N by unfold parentV;exact Nat.one_le_pow _ _ (by decide))
  have lePow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) n3 8
  have n8 : (32:ℝ)≤(N.size:ℝ)^8 := (by norm_num : (32:ℝ)≤(3:ℝ)^8).trans lePow
  have d1 : (mainDegree N:ℝ)+1≤2*N.size := by linarith only [d,n3]
  have d3 : (mainDegree N:ℝ)+3≤2*N.size := by linarith only [d,n3]
  have deg0 : 0≤(mainDegree N:ℝ) := Nat.cast_nonneg _
  have c1 : 0≤8*(2*(N.size:ℝ)) := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) n0)
  have c3 : 0≤(mainDegree N:ℝ)+3 := add_nonneg deg0 (by norm_num)
  calc
    8*((mainDegree N:ℝ)+1)*((mainDegree N:ℝ)+3)
       ≤ 8*(2*(N.size:ℝ))*(2*(N.size:ℝ)) :=
         mul_le_mul (mul_le_mul_of_nonneg_left d1 (by norm_num)) d3 c3 c1
    _ = 32*(N.size:ℝ)^2 := by ring
    _ ≤ (N.size:ℝ)^8*(N.size:ℝ)^2 := mul_le_mul_of_nonneg_right n8 (sq_nonneg _)
    _ = (N.size:ℝ)^10 := by ring
    _ ≤ ShortScorePhysicalWidth.sigma N := by
      rw [ShortScorePhysicalWidth.sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
      exact le_mul_of_one_le_left (pow_nonneg n0 _) (one_le_pow₀ (n := _) V1)

/-- For the actual degree, root interval, parent box and digit recipe, the
total base-form shift lies within half the retained fifth-window radius. -/
theorem centerAt : ∀ᶠ N : ℕ in atTop, ∀ (Q r a b q h : ℕ) (c e : ℕ → ℤ),
    0<Q → 3*ShortScorePhysicalWidth.fieldM N<4*Q → Q≤ShortScorePhysicalWidth.fieldM N → r≤Q →
    0<q → 0<b → a≤b → ShortScorePhysicalWidth.fieldM N*b≤8*h →
    homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ, 0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
    (∀ j, 0≤e j ∧ e j≤1) →
    |((homogeneous (corrected Q r c e) (mainDegree N) (a:ℤ) (b:ℤ):ℤ):ℝ)/(q:ℝ)|≤
      ShortScorePhysicalWidth.outer N q h b ((a:ℝ)/b)/2 := by
  filter_upwards [sourceScales,sampledPrice] with N sizes roots
  intro Q r a b q h c e qp lower QM rq qpos bpos ab root anchor digit bit
  let d := mainDegree N
  let M := ShortScorePhysicalWidth.fieldM N
  let S := (ShortScorePhysicalWidth.sigma N:ℝ)
  let K := ((d:ℝ)+1)*((d:ℝ)+3)
  let row := ‖EvaluationPlane.row d ((a:ℝ)/b)‖
  have b0 : 0<(b:ℝ) := Nat.cast_pos.mpr bpos
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qpos
  have degree0 : 0≤(d:ℝ) := Nat.cast_nonneg _
  have K0 : 0≤K := mul_nonneg (add_nonneg degree0 (by norm_num)) (add_nonneg degree0 (by norm_num))
  have S0 : 0≤S := Nat.cast_nonneg _
  have h0 : 0≤(h:ℝ) := Nat.cast_nonneg _
  have d3 : 3≤d := (ActualFieldDegree.rounding _).2.1
  have db : (b:ℝ)^d=(b:ℝ)^(d-1)*b := by
    nth_rw 1 [show d=(d-1)+1 by omega]
    rw [pow_succ]
  have R1 : 1≤row := rowOne (by omega : 0<d) _
  have width : (M:ℝ)*b≤8*h := by exact_mod_cast root
  have height := parityHeight c e d N r Q M qp rq QM (roots Q qp lower) anchor digit bit
  have magnitude := boxValue (corrected Q r c e) d (a:ℝ) (b:ℝ) (((d:ℝ)+3)*M) b0
    (by rw [abs_of_nonneg (Nat.cast_nonneg a : (0:ℝ)≤a)];exact_mod_cast ab) height
  rw [abs_div,abs_of_pos q0,castHom,Int.cast_natCast,Int.cast_natCast]
  have n1 : (1:ℝ)≤N.size := by exact_mod_cast (show 1≤N.size by omega)
  have n11 : 1≤(N.size:ℝ)^11 := one_le_pow₀ (n := _) n1
  have R4 : 1≤4*(N.size:ℝ)^11*row := by nlinarith only [n11,R1,mul_nonneg (sub_nonneg.mpr n11) (sub_nonneg.mpr R1)]
  have unscaled : K*(M*b)≤S*h := calc
    K*(M*b) ≤ K*(8*h) := mul_le_mul_of_nonneg_left width K0
    _ = (8*((d:ℝ)+1)*((d:ℝ)+3))*h := by dsimp only [K];ring
    _ ≤ S*h := mul_le_mul_of_nonneg_right (samplerPrice sizes.1 sizes.2.1) h0
  have rhs : ShortScorePhysicalWidth.outer N q h b ((a:ℝ)/b)/2 =
      (S*h*(b:ℝ)^(d-1)*(4*(N.size:ℝ)^11*row))/q := by
    dsimp only [ShortScorePhysicalWidth.outer,S,d,row]
    ring
  rw [rhs]
  apply div_le_div_of_nonneg_right _ q0.le
  calc
    |homogeneous (fun j => (corrected Q r c e j:ℝ)) d (a:ℝ) (b:ℝ)|
       ≤ ((d:ℝ)+1)*(((d:ℝ)+3)*M)*b^d := magnitude
    _ = K*(M*b)*b^(d-1) := by rw [db];dsimp only [K];ring
    _ ≤ S*h*b^(d-1) := mul_le_mul_of_nonneg_right unscaled (pow_nonneg b0.le _)
    _ ≤ S*h*b^(d-1)*(4*(N.size:ℝ)^11*row) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg S0 h0) (pow_nonneg b0.le _)) R4

theorem centerBound : ∀ᶠ N : ℕ in atTop, ∀ (Q r a b q h : ℕ) (c e : ℕ → ℤ),
    0<Q → 3*ShortScorePhysicalWidth.fieldM N<4*Q → Q≤ShortScorePhysicalWidth.fieldM N → r≤Q →
    0<q → 0<b → a≤b → b≤parentV N → ShortScorePhysicalWidth.fieldM N*parentV N≤8*h →
    homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ, 0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
    (∀ j, 0≤e j ∧ e j≤1) →
    |((homogeneous (corrected Q r c e) (mainDegree N) (a:ℤ) (b:ℤ):ℤ):ℝ)/(q:ℝ)|≤
      ShortScorePhysicalWidth.outer N q h b ((a:ℝ)/b)/2 := by
  filter_upwards [centerAt] with N bound
  intro Q r a b q h c e qp lower QM rq qpos bpos ab bV root
  exact bound Q r a b q h c e qp lower QM rq qpos bpos ab ((Nat.mul_le_mul_left _ bV).trans root)

private theorem castAbsOfNonneg {x : ℤ} (p : 0≤x) : (x.natAbs:ℝ)=(x:ℝ) := by
  have h : (0:ℝ)≤(x:ℝ) := by exact_mod_cast p
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg h]

private theorem natAbsOfNonneg {x : ℤ} (p : 0≤x) : (x.natAbs:ℤ)=x := by
  rw [Int.natCast_natAbs,abs_of_nonneg p]

/-- The printed lower strip for the rational form, and the original
perturbation step, give the required lower bound on that step. -/
theorem stepFromStrip (N Q r : ℕ) (a b h : ℤ)
    (step : h=2*|(Q:ℤ)*a-(r:ℤ)*b|)
    (strip : ((ShortScorePhysicalWidth.fieldM N:ℝ)*parentV N)/16≤-((Q:ℝ)*a-(r:ℝ)*b)) :
    ShortScorePhysicalWidth.fieldM N*parentV N≤8*h.natAbs := by
  have step0 : 0≤h := by rw [step];exact mul_nonneg (by norm_num) (abs_nonneg _)
  have hR := congrArg (fun z : ℤ => (z:ℝ)) step
  change (h:ℝ)=((2*|(Q:ℤ)*a-(r:ℤ)*b|:ℤ):ℝ) at hR
  push_cast at hR
  rw [←castAbsOfNonneg step0] at hR
  have al := neg_le_abs ((Q:ℝ)*a-(r:ℝ)*b)
  have le : (ShortScorePhysicalWidth.fieldM N:ℝ)*parentV N≤8*h.natAbs := by linarith only [hR,al,strip]
  exact_mod_cast le

open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid

/-- The two actual axes of any determinant phase, with the same base
form at the two points. The phase only changes the grid origin. -/
theorem fittedCenters : ∀ᶠ N : ℕ in atTop, ∀ (Q r : ℕ) (c e : ℕ → ℤ),
    0<Q → 3*ShortScorePhysicalWidth.fieldM N<4*Q → Q≤ShortScorePhysicalWidth.fieldM N → r≤Q →
    homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ, 0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
    (∀ j, 0≤e j ∧ e j≤1) →
    ∀ (g : Geometry) (n : ℕ) (root : Root g n) (v : Input g n root) (j : Fin root.k.natAbs),
    n+2=mainDegree N → g.width=(parentV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    0≤g.a → g.a≤g.b → 0≤g.A → g.A≤g.B →
    v.h=2*|(Q:ℤ)*g.a-(r:ℤ)*g.b| → v.h'=2*|(Q:ℤ)*g.A-(r:ℤ)*g.B| →
    ((ShortScorePhysicalWidth.fieldM N:ℝ)*parentV N)/16≤-((Q:ℝ)*g.a-(r:ℝ)*g.b) →
    ((ShortScorePhysicalWidth.fieldM N:ℝ)*parentV N)/16≤-((Q:ℝ)*g.A-(r:ℝ)*g.B) →
    v.F=homogeneous (corrected Q r c e) (mainDegree N) g.a g.b →
    v.F'=homogeneous (corrected Q r c e) (mainDegree N) g.A g.B →
    |(X g n root v j).center|≤8*(N.size:ℝ)^11*(X g n root v j).width/2 ∧
    |(Y g n root v j).center|≤8*(N.size:ℝ)^11*(Y g n root v j).width/2 := by
  filter_upwards [centerBound] with N center
  intro Q r c e qp Qlo Qhi rq anchor digits bits g n root v j degree box draw
    a0 ab A0 AB hG hG' strip strip' form form'
  have one (a b h F : ℤ) (ap : 0≤a) (bp : 0<b) (hp : 0<h)
      (ab : a≤b) (bV : |(b:ℝ)|≤g.width) (size : ShortScorePhysicalWidth.fieldM N*parentV N≤8*h.natAbs)
      (form : F=homogeneous (corrected Q r c e) (mainDegree N) a b) :
      |(F:ℝ)/(root.q:ℝ)|≤8*(N.size:ℝ)^11*((h:ℝ)*width g n b ((a:ℝ)/b)/(root.q:ℝ))/2 := by
    have ab' : a.natAbs≤b.natAbs := by
      have l : (a.natAbs:ℤ)≤(b.natAbs:ℤ) := by rwa [natAbsOfNonneg ap,natAbsOfNonneg bp.le]
      exact_mod_cast l
    have bV' : b.natAbs≤parentV N := by
      have cap : (b.natAbs:ℝ)≤parentV N := by
        rw [Nat.cast_natAbs,Int.cast_abs,←box]
        exact bV
      exact_mod_cast cap
    have bound := center Q r a.natAbs b.natAbs root.q.natAbs h.natAbs c e qp Qlo Qhi rq
      (Int.natAbs_pos.mpr root.qpos.ne') (Int.natAbs_pos.mpr bp.ne') ab' bV' size anchor digits bits
    rw [natAbsOfNonneg ap,natAbsOfNonneg bp.le,←form,castAbsOfNonneg root.qpos.le,
      castAbsOfNonneg ap,castAbsOfNonneg bp.le] at bound
    have power : mainDegree N-1=n+1 := by omega
    dsimp only [ShortScorePhysicalWidth.outer] at bound
    rw [castAbsOfNonneg hp.le,castAbsOfNonneg bp.le,castAbsOfNonneg root.qpos.le,power,←degree,←draw] at bound
    dsimp only [width]
    convert bound using 1
    ring
  exact ⟨one g.a g.b v.h v.F a0 v.bpos v.hpos ab g.bb (stepFromStrip N Q r _ _ _ hG strip) form,
    one g.A g.B v.h' v.F' A0 v.Bpos v.h'pos AB g.bB (stepFromStrip N Q r _ _ _ hG' strip') form'⟩
end FifthBaseCenter
#print axioms FifthBaseCenter.anchorFromDigits
#print axioms FifthBaseCenter.parityHeight
#print axioms FifthBaseCenter.centerBound
#print axioms FifthBaseCenter.fittedCenters
