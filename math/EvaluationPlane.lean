module

public import CoefficientFibres

@[expose] public section

/-! Astra 6.2. The two real evaluations of the original coefficient vector.
The polynomial kernel is identified with the span of the same columns used by
the discrete Gaussian fibre theorem. -/

noncomputable section
namespace EvaluationPlane
open Polynomial CoefficientFibres Finset
open scoped Polynomial BigOperators RealInnerProductSpace

def row (n : ℕ) (t : ℝ) : Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => t^(j:ℕ))

theorem row_apply (n : ℕ) (t : ℝ) (j : Fin n) : row n t j=t^(j:ℕ) := rfl

theorem evaluate (t : ℝ) (v : Space n) :
    ⟪row n t,v⟫ = (pack (fun i : Fin n => v i)).eval t := by
  rw [PiLp.inner_apply,pack,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_monomial,RCLike.inner_apply,row_apply]
  simpa using mul_comm (t^(i:ℕ)) (v i)

theorem recover (v : Space n) : coefficients n (pack (fun i : Fin n => v i))=v := by
  ext i; rw [coefficients_apply,packCoeff]

def quadratic (s t K : ℝ) : ℝ[X] := C K*((X-C s)*(X-C t))

theorem quadraticDegree (s t K : ℝ) (kz : K≠0) : (quadratic s t K).natDegree=2 := by
  rw [quadratic,natDegree_C_mul kz,natDegree_mul (X_sub_C_ne_zero s) (X_sub_C_ne_zero t),
    natDegree_X_sub_C,natDegree_X_sub_C]

theorem roots (s t : ℝ) (st : s≠t) (p : ℝ[X]) (h : p.eval s=0) (h' : p.eval t=0) :
    (X-C s)*(X-C t) ∣ p := by
  obtain ⟨a,ha⟩ := dvd_iff_isRoot.mpr h
  rw [ha,eval_mul,eval_sub,eval_X,eval_C] at h'
  obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr st.symm))
  exact ⟨b,by rw [ha,hb]; ring⟩

theorem spanKernel (n : ℕ) (s t K : ℝ) (st : s≠t) (kz : K≠0) (v : Space (n+2)) :
    (⟪row (n+2) s,v⟫=0 ∧ ⟪row (n+2) t,v⟫=0) ↔
    ∃ a : Fin n → ℝ,v=∑ j,a j • column n (quadratic s t K) j := by
  let Q := quadratic s t K
  have deg := quadraticDegree s t K kz
  have qz : Q≠0 := by
    intro zero
    change Q.natDegree=2 at deg
    simp [zero] at deg
  constructor
  · rintro ⟨first,second⟩
    let p := pack (fun i : Fin (n+2) => v i)
    obtain ⟨d,hd⟩ := roots s t st p ((evaluate s v).symm.trans first) ((evaluate t v).symm.trans second)
    let g := C K⁻¹ * d
    have eq : p=Q*g := by
      dsimp only [Q,quadratic,g];rw [hd]
      calc
        (X-C s)*(X-C t)*d = (C (K*K⁻¹))*((X-C s)*(X-C t)*d) := by simp [kz]
        _ = _ := by rw [map_mul]; ring
    have dg : g.degree<n := by
      by_cases zero : g=0
      · rw [zero,degree_zero]; exact WithBot.bot_lt_coe _
      · have pz : p≠0 := eq ▸ mul_ne_zero qz zero
        have dp := (natDegree_lt_iff_degree_lt pz).mpr (packDegree (fun i : Fin (n+2) => v i))
        rw [eq,natDegree_mul qz zero,show Q.natDegree=2 from deg] at dp
        exact (natDegree_lt_iff_degree_lt zero).mp (by omega)
    refine ⟨fun i => g.coeff i,?_⟩
    rw [weightedColumns,packPolynomial n g dg]
    change v=coefficients (n+2) (Q*g)
    rw [←eq]; exact (recover v).symm
  · rintro ⟨a,rfl⟩
    rw [weightedColumns]
    have bound : (Q*pack a).degree < (n+2:ℕ) := by
      calc
        _ ≤ Q.degree+(pack a).degree := degree_mul_le _ _
        _ = (2:ℕ)+(pack a).degree := by rw [degree_eq_natDegree qz,show Q.natDegree=2 from deg]
        _ < (n+2:ℕ) := by
          have bound := WithBot.add_lt_add_left (show (2:WithBot ℕ)≠⊥ by decide) (packDegree a)
          simpa [Nat.cast_add,add_comm] using! bound
    have evalQ (u) : ⟪row (n+2) u,coefficients (n+2) (Q*pack a)⟫ = (Q*pack a).eval u := by
      rw [evaluate]; exact congrArg (Polynomial.eval u) (packPolynomial (n+2) _ bound)
    constructor <;> rw [show quadratic s t K=Q from rfl,evalQ] <;>
      simp [Q,quadratic]

theorem integerQuadratic (a b A B : ℤ) (bp : b≠0) (Bp : B≠0) :
    (pairPolynomial a b A B).map (Int.castRingHom ℝ)=
    quadratic ((a:ℝ)/b) ((A:ℝ)/B) ((b:ℝ)*B) := by
  let R := Int.castRingHom ℝ
  have form (i j : ℤ) (jp : j≠0) : (EvaluationKernel.line i j).map R =
      C (j:ℝ)*(X-C ((i:ℝ)/j)) := by
    have nz : (j:ℝ)≠0 := by exact_mod_cast jp
    have red : (j:ℝ)*(i/j)=i := by field_simp
    simp only [EvaluationKernel.line,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,
      R,Int.coe_castRingHom,mul_sub,←map_mul,red]
  rw [pairPolynomial,Polynomial.map_mul,form a b bp,form A B Bp,quadratic,map_mul]
  ring

theorem coordinateBound (v : Space m) (i : Fin m) : |v i| ≤ ‖v‖ := by
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul,PiLp.norm_single,norm_one]
    using abs_real_inner_le_norm (EuclideanSpace.single i (1:ℝ)) v

theorem rowNonzero (n : ℕ) (t : ℝ) : row (n+2) t≠0 := by
  intro zero
  have h := congrArg (fun v : Space (n+2) => v 0) zero
  change t^0=(0:ℝ) at h
  norm_num at h

theorem rowNorm (m : ℕ) {t : ℝ} (range : |t|≤11/12) :
    ‖row m t‖^2 ≤ (1-(11/12:ℝ)^2)⁻¹ := by
  let a : ℝ := (11/12)^2
  have h : t^2≤a := by
    apply sq_le_sq.mpr
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<11/12)]
    exact range
  have term (i : Fin m) : (t^(i:ℕ))^2≤a^(i:ℕ) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg t) h _
  have eq : ‖row m t‖^2 = ∑ i : Fin m,(t^(i:ℕ))^2 := by
    rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
    apply sum_congr rfl; intro i _
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,row_apply]
  rw [eq]
  apply (sum_le_sum (fun i _ => term i)).trans
  rw [Fin.sum_univ_eq_sum_range (fun i => a^i) m]
  have geom := geom_sum_mul a m
  have ap : 0 ≤ (121/144:ℝ)^m := pow_nonneg (by norm_num) _
  dsimp [a] at geom ⊢
  norm_num at geom ⊢
  linarith only [geom,ap]

open KernelSmoothing

theorem slopeDifference (n : ℕ) (s t : ℝ) :
    |t-s| ≤ (1+|s|)*‖remove (row (n+2) s) (row (n+2) t)‖ := by
  let v := remove (row (n+2) s) (row (n+2) t)
  let i : Fin (n+2) := ⟨0,by omega⟩
  let j : Fin (n+2) := ⟨1,by omega⟩
  have eq : v j-s*v i=t-s := by
    dsimp only [v];rw [remove_eq]
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,row_apply,i,j,pow_zero,pow_one]
    ring
  calc
    |t-s| = |v j-s*v i| := congrArg abs eq.symm
    _ ≤ |v j|+|s*v i| := abs_sub _ _
    _ ≤ ‖v‖+|s| *‖v‖ := by
      rw [abs_mul]
      exact add_le_add (coordinateBound v j) (mul_le_mul_of_nonneg_left (coordinateBound v i) (abs_nonneg _))
    _ = _ := by ring

theorem transverse (n : ℕ) {s t : ℝ} (st : s≠t) :
    remove (row (n+2) s) (row (n+2) t) ≠ 0 := by
  intro eq
  have h := slopeDifference n s t
  rw [eq,norm_zero,mul_zero] at h
  exact st (sub_eq_zero.mp (abs_nonpos_iff.mp h)).symm

def correlation (l r : Space m) := ⟪l,r⟫/(‖l‖*‖r‖)
def sine (l r : Space m) := ‖remove l r‖/‖r‖
def normalized (l x : Space m) := ⟪l,x⟫/‖l‖

theorem reciprocalSine (n : ℕ) {s t : ℝ} (hs : |s| ≤ 11/12) (ht : |t| ≤ 11/12) (st : s≠t) :
    (sine (row (n+2) s) (row (n+2) t))⁻¹ ≤ 8/|t-s| := by
  let l := row (n+2) s
  let r := row (n+2) t
  have rp : 0 < ‖r‖ := norm_pos_iff.mpr (rowNonzero n t)
  have pp : 0 < ‖remove l r‖ := norm_pos_iff.mpr (transverse n st)
  have pos := abs_pos.mpr (sub_ne_zero.mpr st.symm)
  have rsmall := rowNorm (n+2) ht
  change ‖r‖^2 ≤ _ at rsmall
  have rfour : ‖r‖ ≤ 4 := by norm_num at rsmall; nlinarith only [rsmall,rp]
  have bound := mul_le_mul_of_nonneg_right (slopeDifference n s t) rp.le
  have mult : (1+|s|)*‖r‖ ≤ 8 := by
    have h := mul_le_mul (show 1+|s|≤2 by linarith) rfour rp.le (by norm_num)
    linarith only [h]
  change (‖remove l r‖/‖r‖)⁻¹≤8/|t-s|
  rw [inv_div,div_le_div_iff₀ pp pos]
  calc
    ‖r‖*|t-s| = |t-s| *‖r‖ := mul_comm _ _
    _ ≤ ((1+|s|)*‖remove l r‖)*‖r‖ := bound
    _ = ((1+|s|)*‖r‖)*‖remove l r‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mult pp.le

def lift (l r x : Space m) :=
  coefficient l x • l + coefficient (remove l r) x • remove l r

theorem component (l x : Space m) (lz : l≠0) :
    coefficient l x*⟪l,l⟫=⟪l,x⟫ := by
  rw [coefficient,real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr lz]

theorem liftValues (l r x : Space m) (lz : l≠0) (pz : remove l r≠0) :
    ⟪l,lift l r x⟫=⟪l,x⟫ ∧ ⟪r,lift l r x⟫=⟪r,x⟫ := by
  let p := remove l r
  have perp : ⟪l,p⟫=0 := remove_orthogonal _ _
  have inv : ⟪p,l⟫=0 := (real_inner_comm _ _).trans perp
  have h1 : ⟪l,lift l r x⟫=⟪l,x⟫ := by
    change ⟪l,coefficient l x • l+coefficient p x • p⟫=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,perp,mul_zero,add_zero,component _ _ lz]
  have h2 : ⟪p,lift l r x⟫=⟪p,x⟫ := by
    change ⟪p,coefficient l x • l+coefficient p x • p⟫=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inv,mul_zero,zero_add,component _ _ pz]
  have decompose : r=p+coefficient l r • l := by rw [show p=r-coefficient l r • l from remove_eq _ _,sub_add_cancel]
  refine ⟨h1,?_⟩
  calc
    ⟪r,lift l r x⟫ = ⟪p+coefficient l r • l,lift l r x⟫ := congrArg (fun z => ⟪z,lift l r x⟫) decompose
    _ = ⟪p+coefficient l r • l,x⟫ := by rw [inner_add_left,real_inner_smul_left,h1,h2,inner_add_left,real_inner_smul_left]
    _ = _ := congrArg (fun z => ⟪z,x⟫) decompose.symm

theorem residualEq (n : ℕ) (s t K : ℝ) (st : s≠t) (kz : K≠0) (x : Space (n+2)) :
    residual (column n (quadratic s t K)) x = lift (row (n+2) s) (row (n+2) t) x := by
  let l := row (n+2) s
  let r := row (n+2) t
  let b := column n (quadratic s t K)
  let y := residual b x
  let z := lift l r x
  have liftE := liftValues l r x (rowNonzero n s) (transverse n st)
  obtain ⟨a,ha⟩ := residual_in_span b x
  have kr := (spanKernel n s t K st kz (∑ j,a j • b j)).2 ⟨a,rfl⟩
  have y1 : ⟪l,y⟫=⟪l,x⟫ := by
    conv_rhs => rw [ha,inner_add_right,kr.1,add_zero]
  have y2 : ⟪r,y⟫=⟪r,x⟫ := by
    conv_rhs => rw [ha,inner_add_right,kr.2,add_zero]
  let w := y-z
  have w1 : ⟪l,w⟫=0 := by rw [show w=y-z from rfl,inner_sub_right,y1,show ⟪l,z⟫=_ from liftE.1,sub_self]
  have w2 : ⟪r,w⟫=0 := by rw [show w=y-z from rfl,inner_sub_right,y2,show ⟪r,z⟫=_ from liftE.2,sub_self]
  obtain ⟨c,hc⟩ := (spanKernel n s t K st kz w).1 ⟨w1,w2⟩
  have orthY : ⟪w,y⟫=0 := by
    rw [hc, sum_inner]
    apply Finset.sum_eq_zero
    intro j _
    change ⟪c j • b j, residual b x⟫ = 0
    rw [real_inner_smul_left, residual_orthogonal b x j, mul_zero]
  have orthZ : ⟪z,w⟫=0 := by
    change ⟪coefficient l x • l+coefficient (remove l r) x • remove l r,w⟫=0
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,remove_eq,inner_sub_left,
      real_inner_smul_left,w1,w2]
    ring
  have same : ‖w‖^2=0 := by
    rw [←real_inner_self_eq_norm_sq]
    calc
      ⟪w,w⟫ = ⟪w,y⟫-⟪w,z⟫ := inner_sub_right _ _ _
      _ = 0 := by rw [orthY,real_inner_comm z w,orthZ,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp same))

theorem liftNorm (l r x : Space m) (lz : l≠0) (pz : remove l r≠0) :
    ‖lift l r x‖^2 = (normalized l x)^2+(normalized (remove l r) x)^2 := by
  have one (v : Space m) (vz : v≠0) : ‖coefficient v x • v‖^2=(normalized v x)^2 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,coefficient,normalized]
    field_simp [norm_ne_zero_iff.mpr vz] <;> ring
  rw [lift,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,remove_orthogonal,
    mul_zero,mul_zero,mul_zero,add_zero,one _ lz,one _ pz]

theorem normalizedPerp (l r x : Space m) (lz : l≠0) (rz : r≠0) (pz : remove l r≠0) :
    normalized (remove l r) x =
    (normalized r x-correlation l r*normalized l x)/sine l r := by
  have l0 := norm_ne_zero_iff.mpr lz
  have r0 := norm_ne_zero_iff.mpr rz
  have p0 := norm_ne_zero_iff.mpr pz
  unfold normalized correlation sine
  rw [show ⟪remove l r,x⟫=⟪r,x⟫-coefficient l r*⟪l,x⟫ by
    rw [remove_eq,inner_sub_left,real_inner_smul_left],coefficient]
  field_simp [l0,r0,p0] <;> ring

theorem quadraticForm (n : ℕ) (s t K σ : ℝ) (st : s≠t) (kz : K≠0) (σp : 0<σ) (x : Space (n+2)) :
    let l := row (n+2) s
    let r := row (n+2) t
    let u := normalized l x/σ
    let v := normalized r x/σ
    GaussianFibres.gaussian σ ‖residual (column n (quadratic s t K)) x‖ =
      Real.exp (-Real.pi*(u^2+(v-correlation l r*u)^2/(sine l r)^2)) := by
  dsimp only
  unfold GaussianFibres.gaussian
  rw [div_pow,residualEq n s t K st kz,
    liftNorm _ _ _ (rowNonzero n s) (transverse n st),
    normalizedPerp _ _ _ (rowNonzero n s) (rowNonzero n t) (transverse n st)]
  have sn : sine (row (n+2) s) (row (n+2) t)≠0 := div_ne_zero
    (norm_ne_zero_iff.mpr (transverse n st)) (norm_ne_zero_iff.mpr (rowNonzero n t))
  apply congrArg Real.exp
  apply congrArg (fun v : ℝ => -Real.pi*v)
  field_simp [σp.ne',sn] <;> ring

theorem sineIdentity (l r : Space m) (lz : l≠0) (rz : r≠0) :
    (correlation l r)^2+(sine l r)^2=1 := by
  have q := sliceNorm lz r 0
  simp only [zero_smul,add_zero] at q
  have ln := norm_ne_zero_iff.mpr lz
  have rn := norm_ne_zero_iff.mpr rz
  have proj : coefficient l r*‖l‖=⟪l,r⟫/‖l‖ := by
    unfold coefficient;field_simp [ln] <;> ring
  rw [proj] at q
  calc
    _ = ((⟪l,r⟫/‖l‖)^2+‖remove l r‖^2)/‖r‖^2 := by
      unfold correlation sine; simp only [div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev];ring
    _ = 1 := by rw [add_comm,←q,div_self (pow_ne_zero 2 rn)]

def homogeneous {n : ℕ} (c : Fin (n+2) → ℤ) (a b : ℤ) :=
  ∑ j : Fin (n+2), c j*a^(j:ℕ)*b^(n+1-(j:ℕ))

theorem physicalLinear {n : ℕ} (c : Fin (n+2) → ℤ) (a b : ℤ) (bz : b≠0) :
    (homogeneous c a b:ℝ) =
    (b:ℝ)^(n+1)*⟪row (n+2) ((a:ℝ)/b),coefficientVector c⟫ := by
  have hb : (b:ℝ)≠0 := by exact_mod_cast bz
  rw [homogeneous,PiLp.inner_apply,mul_sum]
  push_cast
  apply sum_congr rfl
  intro i _
  have bound : (i:ℕ)≤n+1 := by omega
  have power : (b:ℝ)^(n+1)=(b:ℝ)^(n+1-(i:ℕ))*(b:ℝ)^(i:ℕ) := by
    rw [←pow_add,Nat.sub_add_cancel bound]
  rw [power,RCLike.inner_apply,row_apply,coefficientComponent]
  simp only [map_pow,starRingEnd_apply,star_trivial,div_pow]
  field_simp [hb] <;> ring

/-- Both rational coefficients G(P) are negative in the sampled box.
The physical coordinate therefore has the opposite sign to the free projection. -/
theorem physicalCoordinate {n : ℕ} (c : Fin (n+2) → ℤ) (a b : ℤ) (bp : 0<b)
    (F h q σ : ℝ) (hp : 0<h) (qp : 0<q) (σp : 0<σ) :
    let l := row (n+2) ((a:ℝ)/b)
    let X := (F-h*homogeneous c a b)/q
    let T := σ*h*(b:ℝ)^(n+1)*‖l‖/q
    (X-F/q)/T= -(normalized l (coefficientVector c)/σ) := by
  dsimp only
  rw [physicalLinear c a b bp.ne']
  have lp := norm_ne_zero_iff.mpr (rowNonzero n ((a:ℝ)/b))
  have nz : (b:ℝ)≠0 := by exact_mod_cast bp.ne'
  unfold normalized
  field_simp [hp.ne',qp.ne',σp.ne',nz,lp] <;> ring

theorem binaryReference {n : ℕ} (a b A B u v U V : ℤ)
    (hb : b≠0) (hB : B≠0) (h1 : u*a+v*b=1) (h2 : U*A+V*B=1) (det : a*B-A*b≠0)
    (c : Fin (n+2) → ℤ) {σ width : ℝ} (sp : 0<σ) (wp : 0<width)
    (ha' : |(a:ℝ)| ≤ width) (hb' : |(b:ℝ)| ≤ width) (hA' : |(A:ℝ)| ≤ width) (hB' : |(B:ℝ)| ≤ width)
    (he : GaussianFibres.thetaError (σ/(Real.sqrt 6 * width^2)) < 1) :
    let s := (a:ℝ)/b
    let t := (A:ℝ)/B
    let l := row (n+2) s
    let r := row (n+2) t
    let z := coefficientVector c
    let x := normalized l z/σ
    let y := normalized r z/σ
    let ρ := correlation l r
    let τ := sine l r
    let G := Real.exp (-Real.pi*(x^2+(y-ρ*x)^2/τ^2))
    let basis := column n ((pairPolynomial a b A B).map (Int.castRingHom ℝ))
    let e := GaussianFibres.thetaError (σ/(Real.sqrt 6 * width^2))
    let raw := fun d : {d // sameValues a b A B c d} => GaussianFibres.gaussian σ ‖coefficientVector d.val‖
    Summable raw ∧ (1-e)^n*(scaleProduct σ basis*G) ≤ ∑' d,raw d ∧
      (∑' d,raw d) ≤ (1+e)^n*(scaleProduct σ basis*G) := by
  have br : (b:ℝ)≠0 := by exact_mod_cast hb
  have Br : (B:ℝ)≠0 := by exact_mod_cast hB
  have st : (a:ℝ)/b≠(A:ℝ)/B := by
    intro eq
    have hh := (div_eq_div_iff br Br).mp eq
    apply det
    exact_mod_cast sub_eq_zero.mpr hh
  have kernel := binaryGaussianFibre a b A B u v U V hb hB h1 h2 det c sp wp ha' hb' hA' hB' he
  dsimp only at kernel ⊢
  have ref := quadraticForm n ((a:ℝ)/b) ((A:ℝ)/B) ((b:ℝ)*B) σ st (mul_ne_zero br Br) sp (coefficientVector c)
  dsimp only at ref
  rw [←integerQuadratic a b A B hb hB] at ref
  rw [←ref]
  exact kernel


end EvaluationPlane
#print axioms EvaluationPlane.spanKernel
#print axioms EvaluationPlane.integerQuadratic
#print axioms EvaluationPlane.reciprocalSine
#print axioms EvaluationPlane.quadraticForm
#print axioms EvaluationPlane.sineIdentity
#print axioms EvaluationPlane.physicalCoordinate
#print axioms EvaluationPlane.binaryReference
