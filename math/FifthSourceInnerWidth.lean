module

public import FifthSourceIdealPair

@[expose] public section

/-! Astra 6.2. The determinant and the reciprocal sine cancel in the
inner Gaussian row of the actual fifth-source coefficient pair. -/
noncomputable section
namespace FifthSourceInnerWidth
open Real GaussianFibres FifthIncoming FifthSourceIdealPair
open scoped Classical

theorem periodAngle {n q y M V P Q r : ℕ} [NeZero q] (s : ZMod q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {v w : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s) (vw : v≠w)
    (g : BinaryCoefficientLaw.Geometry) (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ))
    (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ)) :
    let k := (sourceDet v w).natAbs/q
    let τ := PhysicalCoefficientGrid.sinAngle g n
    0<k ∧ 0<τ ∧ (k:ℝ)/τ≤8*(V:ℝ)^2/q := by
  intro k τ
  have ⟨dn,dv⟩ := sourcePairDeterminant s hQ hr hv hw vw
  have dp := Int.natAbs_pos.mpr dn
  have gq : q∣(sourceDet v w).natAbs := Int.ofNat_dvd_left.mp dv
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have kp : 0<k := Nat.div_pos (Nat.le_of_dvd dp gq) (NeZero.pos q)
  have tp : 0<τ := (PhysicalPairOmission.angles g n).1
  have angle : τ⁻¹≤8*(V:ℝ)^2/|(sourceDet v w:ℝ)| := by
    dsimp only [τ,PhysicalCoefficientGrid.sinAngle,PhysicalCoefficientGrid.l,PhysicalCoefficientGrid.l']
    rw [av,bv,aw,bw]
    push_cast
    exact sourceAngleRange (n:=n) s hQ hr hv hw vw
  have eq : (k:ℝ)*(q:ℝ)=|(sourceDet v w:ℝ)| := by
    calc
      _ = ((sourceDet v w).natAbs:ℝ) := by exact_mod_cast Nat.div_mul_cancel gq
      _ = _ := by rw [Nat.cast_natAbs,Int.cast_abs]
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  refine ⟨kp,tp,?_⟩
  calc
    _ = (k:ℝ)*τ⁻¹ := div_eq_mul_inv _ _
    _ ≤ (k:ℝ)*(8*(V:ℝ)^2/|(sourceDet v w:ℝ)|) := mul_le_mul_of_nonneg_left angle kr.le
    _ = _ := by rw [←eq]; field_simp [kr.ne',qp.ne'] <;> ring

theorem scalarWidthAtLeast (n : ℕ) (v : ℕ×ℕ) (bp : 0<v.2) {σ : ℝ} (σz : 0≤σ) :
    σ≤scalarWidth n v σ := by
  have norm : 1≤‖EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)‖ := by
    simpa only [EvaluationPlane.row_apply,Fin.val_zero,pow_zero,abs_one] using
      EvaluationPlane.coordinateBound (EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)) 0
  have b : (1:ℝ)≤v.2 := Nat.one_le_cast.mpr bp
  have cap := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := (n+1)) b) norm
  simpa only [scalarWidth,mul_one] using mul_le_mul_of_nonneg_left cap σz

theorem innerRows {q V h k K : ℕ} (qp : 0<q) (Vp : 0<V) (hp : 0<h) (kp : 0<k)
    (Kk : K≤k) {τ S A C X : ℝ} (τp : 0<τ) (A1 : 1≤A) (Cz : 0≤C)
    (period : (k:ℝ)/τ≤8*(V:ℝ)^2/q) (noise : 16*(V:ℝ)^2≤S) :
    let T := S*h/q
    let ell := PhysicalCentralRows.length (A*τ*T)
    X≤C*A^11*T → (2*(h*k)≤ell) ∧ thetaError (τ*T/(h*k:ℕ))≤1/2 ∧
      ∀y:ℕ,2*X*y*K/ell≤8*C*A^10*y*(V:ℝ)^2/q := by
  intro T ell cap
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have Sp : 0<S := (show 0<16*(V:ℝ)^2 by positivity).trans_le noise
  have Tp : 0<T := div_pos (mul_pos Sp hr) qr
  have mesh : (2:ℝ)≤τ*T/((h:ℝ)*k) := by
    have u := mul_le_mul_of_nonneg_left period (by norm_num : (0:ℝ)≤2)
    have b := div_le_div_of_nonneg_right noise qr.le
    have e : 2*(k:ℝ)/τ≤S/q := by
      calc
        _ = 2*((k:ℝ)/τ) := by ring
        _ ≤ 2*(8*(V:ℝ)^2/q) := u
        _ = 16*(V:ℝ)^2/q := by ring
        _ ≤ _ := b
    have left := (div_le_iff₀ τp).mp e
    have hk : (2:ℝ)*((h:ℝ)*k)≤τ*T := by
      calc
        _ = (2*(k:ℝ))*h := by ring
        _ ≤ (S/(q:ℝ)*τ)*h := mul_le_mul_of_nonneg_right left hr.le
        _ = _ := by dsimp [T]; ring
    exact (le_div_iff₀ (mul_pos hr kr)).mpr hk
  have mesh' : (2:ℝ)≤τ*T/((h*k:ℕ):ℝ) := by simpa only [Nat.cast_mul] using mesh
  have lbound : 2*A*τ*T≤(ell:ℝ) := by
    have z := Nat.le_ceil (2*(A*τ*T))
    simpa only [ell,PhysicalCentralRows.length,Nat.cast_add,Nat.cast_ofNat] using
      ((by simpa only [mul_assoc] using z : 2*A*τ*T≤(⌈2*(A*τ*T)⌉₊:ℝ)).trans
        (le_add_of_nonneg_right (by norm_num : 0≤(2:ℝ))))
  have tr : 0<τ*T := mul_pos τp Tp
  have lp : 0<(ell:ℝ) := (show 0<2*A*τ*T by positivity).trans_le lbound
  refine ⟨?_,(thetaErrorAntitone (by norm_num : (0:ℝ)<2) mesh').trans GaussianContent.flatTwo,?_⟩
  · have mes := (le_div_iff₀ (mul_pos hr kr)).mp mesh
    have ad := mul_le_mul_of_nonneg_right A1 tr.le
    exact_mod_cast (show (2:ℝ)*((h:ℝ)*k)≤ell by nlinarith only [mes,ad,lbound])
  · intro y
    have c1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg y)) (Nat.cast_nonneg K)
    have c2 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr Kk : (K:ℝ)≤k)
      (by positivity : 0≤2*(C*A^11*T)*(y:ℝ))
    have low : 0<2*A*τ*T := by positivity
    calc
      _ ≤ (2*(C*A^11*T)*(y:ℝ)*k)/(ell:ℝ) := div_le_div_of_nonneg_right (c1.trans c2) lp.le
      _ ≤ (2*(C*A^11*T)*(y:ℝ)*k)/(2*A*τ*T) := div_le_div_of_nonneg_left (by positivity) low lbound
      _ = C*A^10*(y:ℝ)*(k/τ) := by field_simp <;> ring
      _ ≤ C*A^10*(y:ℝ)*(8*(V:ℝ)^2/q) := mul_le_mul_of_nonneg_left period (by positivity)
      _ = _ := by ring

/-- The fifth-source inner row uses the actual point widths, physical
period, incoming prime and input bit-length radius. -/
theorem actualInnerRows {N n q y M V P Q r K : ℕ} [Fact q.Prime] (Np : 0<N)
    (_schedule : V=FifthWindowCase.parentV N) (q2 : 2<q) (qv : q≤V/2)
    (s : ZMod q) (hs : admissible q Q r s) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {v w : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s) (vw : v≠w)
    (g : BinaryCoefficientLaw.Geometry) (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ))
    (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ)) (noise : 16*(V:ℝ)^2≤g.σ) (X : ℝ) :
    let k := (sourceDet v w).natAbs/q
    let τ := PhysicalCoefficientGrid.sinAngle g n
    let h := (multiplier Q r w).natAbs
    let A := (N.size:ℝ)
    let T := scalarWidth n w g.σ*(h:ℝ)/q
    let ell := PhysicalCentralRows.length (A*τ*T)
    K≤k → X≤32*A^11*T → (2*(h*k)≤ell) ∧ thetaError (τ*T/(h*k:ℕ))≤1/2 ∧
      ∀ y₀:ℕ,2*X*y₀*K/ell≤256*A^10*y₀*(V:ℝ)^2/q := by
  intro k τ h A T ell Kk cap
  have ⟨kp,tp,period⟩ := periodAngle (n:=n) s hQ hr hv hw vw g av bv aw bw
  have bu := multiplierModUnit q2 qv hQ hr s hs hw
  have hp : 0<h := Int.natAbs_pos.mpr (fun eq => bu (by rw [eq,Int.cast_zero]))
  have ⟨_,wb,_,_,wd,_⟩ := sourcePointGeometry s hQ hr hw
  have bp := (Nat.zero_le _).trans_lt wb
  have Vp := bp.trans_le (denominatorLe wd)
  have sz := scalarWidthAtLeast n w bp (zero_le_one.trans g.σlarge)
  have A1 : 1≤A := Nat.one_le_cast.mpr (Nat.size_pos.mpr Np)
  have bd := innerRows (Fact.out : q.Prime).pos Vp hp kp Kk tp A1 (by norm_num : (0:ℝ)≤32)
    period (noise.trans sz) cap
  norm_num at bd
  simpa only [Nat.cast_mul] using bd

/-- The uniform logarithmic budget. The scheduled ratios are
`log V/log y → 61/50` and `log A/log y → 0`. -/
theorem logInflation {A y V : ℝ} (Ap : 0<A) (yp : 0<y) (Vp : 0<V)
    (a : log A≤(1/100:ℝ)*log y) (v : log V≤(123/100:ℝ)*log y)
    (c : log 256≤(2/5:ℝ)*log y) (y1 : 1≤y) :
    log (256*A^10*y*V^2)≤4*log y := by
  rw [log_mul (by positivity : 256*A^10*y≠0) (pow_ne_zero _ Vp.ne'),
    log_mul (by positivity : 256*A^10≠0) yp.ne',
    log_mul (by norm_num : (256:ℝ)≠0) (pow_ne_zero _ Ap.ne'),
    log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [a,v,c,log_nonneg y1]

end FifthSourceInnerWidth

#print axioms FifthSourceInnerWidth.periodAngle
#print axioms FifthSourceInnerWidth.scalarWidthAtLeast
#print axioms FifthSourceInnerWidth.innerRows
#print axioms FifthSourceInnerWidth.actualInnerRows
#print axioms FifthSourceInnerWidth.logInflation
