module

public import FifthSourcePairCase
public import DyadicSearchLaw
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-! Astra 6.2. Centered digits and the binary correction for the fifth own source. -/
noncomputable section
namespace FifthOwnSeparated
open Filter Real Finset Polynomial IntegerInputScales FifthIncoming FifthWindowCase FifthSourcePairCase
open scoped Classical

/-- One exact degree step. The representative is the centered residue
specified by the algorithm, lifted with an exact integer quotient. -/
private theorem centeredStep (Q r j : ℕ) [Fact Q.Prime] (r0 : (r:ZMod Q)≠0) (z : ℤ) :
    ∃ a w : ℤ, w*(Q:ℤ)+a*(r:ℤ)^j=z ∧ |(a:ℝ)|≤(Q:ℝ)/2 := by
  let u : ZMod Q := (z:ZMod Q)/(r:ZMod Q)^j
  let a := u.valMinAbs
  have zg : ((z-a*(r:ℤ)^j:ℤ):ZMod Q)=0 := by
    push_cast
    rw [ZMod.coe_valMinAbs,div_mul_cancel₀ _ (pow_ne_zero _ r0),sub_self]
  obtain ⟨w,wEq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zg
  have lo : -(Q:ℝ)<(a:ℝ)*2 := by exact_mod_cast u.valMinAbs_mem_Ioc.1
  have hi : (a:ℝ)*2≤(Q:ℝ) := by exact_mod_cast u.valMinAbs_mem_Ioc.2
  exact ⟨a,w,by linear_combination -wEq,abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩⟩

private theorem digitChain (Q r : ℕ) [Fact Q.Prime] (r0 : (r:ZMod Q)≠0) (d : ℕ) (z : ℤ) :
    ∃ c R : ℕ→ℤ, R 0=c 0 ∧ R d=z ∧
      (∀ j<d,R j*(Q:ℤ)+c (j+1)*(r:ℤ)^(j+1)=R (j+1)) ∧
      (∀ j : ℕ,0<j → j≤d → |(c j:ℝ)|≤(Q:ℝ)/2) := by
  induction d generalizing z with
  | zero => exact ⟨fun _ => z,fun _ => z,rfl,rfl,by omega,by omega⟩
  | succ d ih =>
    obtain ⟨a,w,eq,ha⟩ := centeredStep Q r (d+1) r0 z
    obtain ⟨c,R,c0,rd,chain,digits⟩ := ih w
    let c' (j : ℕ) := if j=d+1 then a else c j
    let R' (j : ℕ) := if j=d+1 then z else R j
    refine ⟨c',R',?_,by simp [R'],?_,?_⟩
    · simpa [c',R'] using c0
    · intro j hj
      by_cases jm : j=d
      · subst j
        simpa [c',R',rd,show d≠d+1 by omega] using eq
      · have jlt : j<d := by omega
        have js : j≠d+1 := by omega
        have next : j+1≠d+1 := by omega
        simpa only [c',R',if_neg js,if_neg next] using chain j jlt
    · intro j jp hj
      by_cases top : j=d+1
      · simpa [c',top] using ha
      · simpa [c',top] using digits j jp (by omega)

theorem centeredDigits (Q r d : ℕ) [Fact Q.Prime] (rp : 0<r) (rq : r<Q) (N : ℤ) :
    ∃ c : ℕ→ℤ, FifthBaseCenter.homogeneous c d (r:ℤ) (Q:ℤ)=N ∧
      ∀ j : ℕ,0<j → j≤d → |(c j:ℝ)|≤(Q:ℝ)/2 := by
  have r0 : (r:ZMod Q)≠0 := by
    intro h
    have div := (ZMod.natCast_eq_zero_iff r Q).mp h
    exact (Nat.not_dvd_of_pos_of_lt rp rq) div
  obtain ⟨c,R,c0,rd,chain,digits⟩ := digitChain Q r r0 d N
  exact ⟨c,FifthBaseCenter.anchorFromDigits c R d r Q N c0 rd chain,digits⟩

private theorem correctedAnchor (Q r d : ℕ) (c R e : ℕ→ℤ) (N : ℤ)
    (c0 : R 0=c 0) (rd : R d=N)
    (chain : ∀ j<d,R j*(Q:ℤ)+c (j+1)*(r:ℤ)^(j+1)=R (j+1)) (ed : e d=0) :
    FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) d (r:ℤ) Q=N := by
  let S (j : ℕ) := R j-(r:ℤ)^(j+1)*e j
  apply FifthBaseCenter.anchorFromDigits _ S
  · simp [S,c0,FifthBaseCenter.corrected]
  · simp [S,rd,ed]
  · intro j hj
    simp only [S,FifthBaseCenter.corrected,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [show j+1+1=(j+1)+1 from rfl,pow_succ (r:ℤ) (j+1)]
    linear_combination chain j hj

private def univariate (d : ℕ) (c : ℕ→ℤ) : Polynomial (ZMod 2) :=
  baseForm 2 (fun j : Fin (d+1) => c j)

private theorem univariateCoeff (d j : ℕ) (c : ℕ→ℤ) :
    (univariate d c).coeff j=if j≤d then (c j:ZMod 2) else 0 := by
  unfold univariate baseForm
  simp only [Polynomial.finsetSum_coeff,coeff_C_mul_X_pow]
  by_cases hj : j≤d
  · rw [if_pos hj]
    rw [Finset.sum_eq_single ⟨j,Nat.lt_succ_iff.mpr hj⟩]
    · simp
    · intro b _ h
      have ne : j≠b.val := fun he => h (Fin.ext he.symm)
      simp [ne]
    · simp
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro b _
    have ne : j≠b.val := by have := b.isLt; omega
    simp [ne]

private theorem univariateDegree (d : ℕ) (c : ℕ→ℤ) : (univariate d c).natDegree≤d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [univariateCoeff,not_le_of_gt hi]

private theorem binaryOne {B : Polynomial (ZMod 2)} (bi : Irreducible B) (large : 1<B.natDegree)
    (u : ZMod 2) : B.eval u=1 := by
  have no : B.eval u≠0 := by
    intro h
    obtain ⟨p,hp⟩ := Polynomial.dvd_iff_isRoot.mpr h
    have unit := bi.isUnit_or_isUnit hp
    rcases unit with l|r
    · exact (not_isUnit_of_natDegree_pos _ (by simp) l)
    · have degree := natDegree_mul (X_sub_C_ne_zero u) (IsUnit.ne_zero r)
      rw [natDegree_X_sub_C,natDegree_eq_zero_of_isUnit r,add_zero,←hp] at degree
      omega
  by_contra h
  have eu : (B.eval u).val=0 ∨ (B.eval u).val=1 := by have := ZMod.val_lt (B.eval u); omega
  rcases eu with z|o
  · exact no ((ZMod.val_eq_zero _).mp z)
  · exact h (by rw [←ZMod.natCast_zmod_val (B.eval u),o,Nat.cast_one])

/-- Apply the centered-digit construction and lift the coefficients of
the binary quotient to zero or one. The prescribed target can be the
first irreducible polynomial selected by the algorithm. -/
theorem baseForBinary (n Q r N : ℕ) [Fact Q.Prime] (rp : 0<r) (rq : r<Q) (qo : Odd Q) (No : Odd N)
    (B : Polynomial (ZMod 2)) (bi : Irreducible B) (Bd : B.natDegree=n+2) :
    ∃ c e : ℕ→ℤ,
      FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
      (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧
      (∀ j,0≤e j ∧ e j≤1) ∧
      FieldIncidences.evaluation (fixed n Q r c e) (r,Q)=N ∧ baseForm 2 (fixed n Q r c e)=B := by
  have r0 : (r:ZMod Q)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt rp rq) ((ZMod.natCast_eq_zero_iff r Q).mp h)
  obtain ⟨c,R,c0,rd,chain,digits⟩ := digitChain Q r r0 (n+2) N
  have anchor := FifthBaseCenter.anchorFromDigits c R (n+2) r Q N c0 rd chain
  have hQ := ZMod.natCast_eq_one_iff_odd.mpr qo
  have hN := ZMod.natCast_eq_one_iff_odd.mpr No
  have cAt : (univariate (n+2) c).eval (r:ZMod 2)=1 := by
    have obs : ∑ j : Fin (n+2+1), c j*(r:ℤ)^(j:ℕ)*(Q:ℤ)^(n+2-j.val)=(N:ℤ) := by
      exact (Fin.sum_univ_eq_sum_range (fun j => c j*(r:ℤ)^j*(Q:ℤ)^(n+2-j)) _).trans anchor
    have h := @baseAnchor (n+2) 2 ⟨Nat.prime_two⟩ (fun j => c j) r Q N (by rw [hQ]; decide) obs
    simpa [univariate,hQ,hN] using h
  let D := B-univariate (n+2) c
  have divisible : X-C (r:ZMod 2)∣D := Polynomial.dvd_iff_isRoot.mpr (by
    change (B-univariate (n+2) c).eval (r:ZMod 2)=0
    rw [eval_sub,binaryOne bi (by omega),cAt,sub_self])
  obtain ⟨E,hE⟩ := divisible
  have Ed : E.natDegree<n+2 := by
    by_cases E0 : E=0
    · simp [E0]
    have top := natDegree_mul (X_sub_C_ne_zero (r:ZMod 2)) E0
    rw [←hE,natDegree_X_sub_C] at top
    have bound : D.natDegree≤n+2 := by
      exact (natDegree_sub_le_of_le Bd.le (univariateDegree _ _)).trans (max_le le_rfl le_rfl)
    omega
  let e (j : ℕ) : ℤ := (E.coeff j).val
  have eCast (j : ℕ) : (e j:ZMod 2)=E.coeff j := by simp [e,ZMod.natCast_zmod_val]
  have bits (j : ℕ) : 0≤e j ∧ e j≤1 := by
    have small := ZMod.val_lt (E.coeff j)
    have h : (E.coeff j).val≤1 := by omega
    exact ⟨Int.natCast_nonneg _,by change (↑(E.coeff j).val:ℤ)≤1; exact_mod_cast h⟩
  have etop : e (n+2)=0 := by simp [e,coeff_eq_zero_of_natDegree_lt Ed]
  have corrected := correctedAnchor Q r (n+2) c R e N c0 rd chain etop
  have evaluation : FieldIncidences.evaluation (fixed n Q r c e) (r,Q)=(N:ℤ) := by
    unfold FieldIncidences.evaluation ProjectiveRoots.homogeneous fixed
    exact (Fin.sum_univ_eq_sum_range (fun j => FifthBaseCenter.corrected Q r c e j*(r:ℤ)^j*(Q:ℤ)^(n+2-j)) _).trans corrected
  have identity : B=univariate (n+2) c+(X-C (r:ZMod 2))*E := by
    change B-univariate (n+2) c=(X-C (r:ZMod 2))*E at hE
    linear_combination hE
  refine ⟨c,e,anchor,digits,bits,evaluation,?_⟩
  change univariate (n+2) (FifthBaseCenter.corrected Q r c e)=B
  apply Polynomial.ext
  intro j
  by_cases hj : j≤n+2
  · rw [univariateCoeff,if_pos hj,identity,coeff_add,sub_mul,coeff_sub,coeff_C_mul,univariateCoeff,if_pos hj]
    cases j with
    | zero => simp [FifthBaseCenter.corrected,eCast,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
    | succ j =>
      simp only [FifthBaseCenter.corrected,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,
        Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,hQ,one_mul,coeff_X_mul,eCast]
      ring
  · rw [univariateCoeff,if_neg hj,coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree<j)]

/-- Existence for every positive degree from the finite field of order
`2^d`. This also establishes that the finite binary-polynomial search
has a target in the prescribed degree. -/
theorem binaryTarget (d : ℕ) (dp : d≠0) :
    ∃ B : Polynomial (ZMod 2), B.Monic ∧ Irreducible B ∧ B.natDegree=d := by
  let K := GaloisField 2 d
  obtain ⟨x,hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) K
  have xi : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
  refine ⟨minpoly (ZMod 2) x,minpoly.monic xi,minpoly.irreducible xi,?_⟩
  rw [←IntermediateField.adjoin.finrank xi,hx,IntermediateField.finrank_top']
  exact GaloisField.finrank 2 dp

/-- The rounded preprocessing cutoff of the finite fifth-source schedule. -/
def roughCutoff (N : ℕ) : ℕ := 2^topBits N

theorem coefficientPrices : ∀ᶠ N : ℕ in atTop,
    64≤N.size ∧ 8*mainDegree N≤N.size ∧ 0<ShortScorePhysicalWidth.sigma N ∧
    H N≤N.size ∧ 1≤ShortDescent.rate N ∧ ShortDescent.rate N≤N.size := by
  have deg := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [deg,geometry,lamTop.eventually_ge_atTop 8,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,eventually_gt_atTop (0:ℕ)] with N deg geo lam8 large np
  have pos := zero_lt_one.trans_le geo.1
  have ln := InputDegreeScale.disparity N np
  have j0 : 0≤(N.size:ℝ) := Nat.cast_nonneg _
  have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have logcap : log (N:ℝ)≤N.size := ln.1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left log2 j0)
  have dlam : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ (by linarith only [lam8])
  have Dcap : D N≤log (N:ℝ) := (le_mul_of_one_le_right pos.le geo.2.1).trans_eq dlam
  have cap (t : ℝ) (ht : t≤1) : (D N)^t≤D N :=
    (rpow_le_rpow_of_exponent_le geo.1 ht).trans_eq (rpow_one _)
  have hdeg : (mainDegree N:ℝ)≤(D N)^(1/3:ℝ) :=
    ((div_lt_one (rpow_pos_of_pos pos _)).mp deg).le
  have d8 : (8:ℝ)*(mainDegree N:ℝ)≤N.size := calc
    _ ≤ 8*D N := mul_le_mul_of_nonneg_left (hdeg.trans (cap _ (by norm_num))) (by norm_num)
    _ ≤ D N*lam N := by simpa only [mul_comm (8:ℝ) (D N)] using mul_le_mul_of_nonneg_left lam8 pos.le
    _ ≤ _ := dlam.symm ▸ logcap
  have s : 0<ShortScorePhysicalWidth.sigma N := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
    (Nat.pow_pos (Nat.size_pos.mpr np))
  have hu : H N≤N.size := (mul_le_mul_of_nonneg_right (cap _ (by norm_num : (1/3:ℝ)≤1))
    (by linarith only [lam8])).trans (dlam.symm ▸ logcap)
  exact ⟨large,by exact_mod_cast d8,s,hu,one_le_rpow geo.1 (by norm_num),
    (cap _ (by norm_num : (13/100:ℝ)≤1)).trans (Dcap.trans logcap)⟩

theorem samplingPrimeAbove (N Q : ℕ) (big : 64≤N.size) (dsmall : 8*mainDegree N≤N.size)
    (hQ : Q∈fieldPrimes (ShortScorePhysicalWidth.fieldM N)) : 2≤roughCutoff N ∧ roughCutoff N<Q := by
  have kp : 0<2*kTop N := Nat.mul_pos (by decide) (topRounding N).1
  have k2 : mainDegree N≤2*kTop N := by unfold kTop; omega
  have q2 : 2≤(N.size-5)/(2*kTop N) := by
    apply (Nat.le_div_iff_mul_le kp).mpr
    have kl := (topRounding N).2.1
    omega
  have top : (topBits N+1)*(2*kTop N)≤N.size-5 := by
    have h := Nat.div_mul_le_self (N.size-5) (2*kTop N)
    have eq : topBits N+1=(N.size-5)/(2*kTop N) := by unfold topBits; omega
    rwa [eq]
  have pcap := (Nat.mul_le_mul_left (topBits N+1) k2).trans top
  have powBound : 2^((topBits N+1)*mainDegree N)≤N := Nat.lt_size.mp (pcap.trans_lt (by omega))
  have degreePos : (0:ℝ)<mainDegree N := Nat.cast_pos.mpr ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have Mp : 2^(topBits N+1)≤ShortScorePhysicalWidth.fieldM N := by
    unfold ShortScorePhysicalWidth.fieldM
    apply Nat.le_floor
    rw [one_div,le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) degreePos,rpow_natCast]
    exact_mod_cast (by rwa [←pow_mul] : (2^(topBits N+1):ℕ)^mainDegree N≤N)
  have Mc : 2*roughCutoff N≤ShortScorePhysicalWidth.fieldM N := by
    simpa only [roughCutoff,pow_succ,mul_comm] using Mp
  have Qlo := (fieldPrimeData hQ).2.1
  have two : 2≤roughCutoff N := by
    unfold roughCutoff
    exact (show 2^1≤2^topBits N from Nat.pow_le_pow_right (by decide) (by unfold topBits; omega))
  exact ⟨two,by omega⟩

private theorem finiteAllowance {N : ℕ} (j64 : 64≤N.size) (hl : H N≤N.size)
    (r1 : 1≤ShortDescent.rate N) (rl : ShortDescent.rate N≤N.size) {x y : ℝ}
    (dx : exp (-(2048*H N))≤x) (dy : exp (-(2048*H N))≤y) :
    x*y*exp (-(77*ShortDescent.rate N))+2*exp (-((N.size:ℝ)^10))≤
      x*y*exp (-(76*ShortDescent.rate N)) := by
  let R := ShortDescent.rate N
  let j := (N.size:ℝ)
  have x0 := (exp_pos _).le.trans dx
  have y0 := (exp_pos _).le.trans dy
  have jL : 64≤j := by dsimp only [j]; exact_mod_cast j64
  have large : 1+4096*H N+77*R≤j^10 := by
    have sq := mul_le_mul_of_nonneg_right jL (show 0≤j by linarith only [jL])
    have cu := mul_le_mul_of_nonneg_right sq (show 0≤j by linarith only [jL])
    have cl := mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ)≤64)
    have eq : j^3=j*j*j := by ring
    have cube : 4096*j≤j^3 := by linarith only [eq,cu,cl]
    have quad : 262144*j≤j^4 := by
      have mul := mul_le_mul_of_nonneg_right cube (show 0≤j by linarith only [jL])
      have sqm := mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ)≤4096)
      nlinarith only [mul,sqm]
    apply (show 1+4096*H N+77*R≤j^4 by dsimp only [j,R] at *; linarith only [quad,hl,rl,jL]).trans
    exact pow_le_pow_right₀ (by linarith only [jL]) (by decide)
  have e1 : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp 1]
  have budget : 2*exp (-(j^10))≤x*y*exp (-(77*R)) := calc
    _ ≤ exp 1*exp (-(j^10)) := mul_le_mul_of_nonneg_right e1 (exp_pos _).le
    _ ≤ exp (-(2048*H N))*exp (-(2048*H N))*exp (-(77*R)) := by
      rw [←exp_add,←exp_add,←exp_add]
      apply exp_le_exp.mpr
      linarith only [large]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul dx dy (exp_pos _).le x0) (exp_pos _).le
  have spare : (2:ℝ)≤exp R := by
    exact e1.trans (exp_le_exp.mpr r1)
  calc
    _ ≤ x*y*exp (-(77*R))+x*y*exp (-(77*R)) := add_le_add_right budget _
    _ = x*y*(2*exp (-(77*R))) := by ring
    _ ≤ x*y*(exp R*exp (-(77*R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right spare (exp_pos _).le) (mul_nonneg x0 y0)
    _ = _ := by rw [←exp_add,show R+ -(77*R)= -(76*R) by ring]

set_option maxHeartbeats 1800000 in
/-- At each odd sampled environment, construct the base form before
the rational tag or the pair is chosen. The binary target is the
monic irreducible polynomial fixed in the coefficient algorithm. -/
theorem ownSeparated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (n Q r A B : ℕ), n+2=mainDegree N →
      A.Prime → B.Prime → N=A*B → Odd N → Odd Q →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      M*V<8*A → M*V<8*B → V≤3*M/4 → Q∈fieldPrimes M → r∈offsets M →
      ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
      ∃ c e : ℕ→ℤ,
        FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
        (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧
        (∀ j,0≤e j ∧ e j≤1) ∧
        let f := fixed n Q r c e
        FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b ∧
        ∀ (P p y : ℕ), p∈sourcePrimes P →
        ∀ v w : ℕ×ℕ, v∈ownPoints y M V p Q r → w∈ownPoints y M V p Q r →
        v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
        |FibreWeights.mean (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ))
          (fun a => ownResidual N n Q r C f v (VectorCoefficientLaw.listed a)*
            ownResidual N n Q r C f w (VectorCoefficientLaw.listed a))| ≤
        FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊*FifthRadialDensity.ρ N ⌊ownRadius N n Q r w⌋₊*
          exp (-(77*ShortDescent.rate N)) := by
  filter_upwards [ownSeparatedWithBase rh grh C Cp] with N hp
  intro n Q r A B degree aPrime bPrime shape No Qo M V sizeA sizeB Vc hQ hr b monic binary bd
  with_reducible
    haveI : Fact Q.Prime := ⟨(fieldPrimeData hQ).1⟩
    have hr' : r∈Ioc (M/2) (3*M/4) := by simpa only [offsets] using hr
    have lo : M/2<r := (mem_Ioc.mp hr').1
    have rp : 0<r := (Nat.zero_le _).trans_lt lo
    obtain ⟨c,e,anchor,digits,bits,evaluation,form⟩ := baseForBinary n Q r N rp (offsetLt hQ hr) Qo No b binary bd
  refine ⟨c,e,anchor,digits,bits,evaluation,form,?_⟩
  intro P p y pIn v w hv hw distinct gap
  have anchor' : FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N := by
    rw [←degree]; exact anchor
  have digits' (j : ℕ) (jp : 0<j) (jd : j≤mainDegree N) : |(c j:ℝ)|≤(Q:ℝ)/2 :=
    digits j jp (degree ▸ jd)
  with_reducible
    exact hp n P p Q r A B y c e degree aPrime bPrime shape sizeA sizeB Vc hQ hr pIn
      anchor' digits' bits evaluation (form.symm ▸ binary) (form.symm ▸ monic) (form.symm ▸ bd)
      v w hv hw distinct gap

/-- The actual signed fifth-source product on a completed coefficient tape. -/
def ownProduct (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (a : Fin (n+2)→ℤ) : ℝ :=
  ownResidual N n Q r C f v (VectorCoefficientLaw.listed a)*
    ownResidual N n Q r C f w (VectorCoefficientLaw.listed a)

private theorem ownProductBound (N n Q r : ℕ) (C : ℝ) (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (a : Fin (n+2)→ℤ) : |ownProduct N n Q r C f v w a|≤1 := by
  unfold ownProduct ownResidual
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (FifthRetainedPair.rangeUnit N _ _ C _)
    (FifthRetainedPair.rangeUnit N _ _ C _) (abs_nonneg _) zero_le_one

set_option maxHeartbeats 2000000 in
/-- Own-source separated pairs on the actual finite dyadic coefficient
tape, including exhausted coordinates. The base is chosen before the
tag and the two source points. The unit proof uses only roughness and
the original rational numerator support. -/
theorem roughFiniteSeparated (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀ (n Q r : ℕ), n+2=mainDegree N →
      (∀ l : ℕ, l.Prime → l≤roughCutoff N → ¬l∣N) →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M →
      ∀ b : Polynomial (ZMod 2), b.Monic → Irreducible b → b.natDegree=n+2 →
      ∃ c e : ℕ→ℤ,
        FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N ∧
        (∀ j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) ∧
        (∀ j,0≤e j ∧ e j≤1) ∧
        let f := fixed n Q r c e
        FieldIncidences.evaluation f (r,Q)=N ∧ baseForm 2 f=b ∧
        ∀ (P p y : ℕ), p∈sourcePrimes P → p≤roughCutoff N → y≤roughCutoff N →
        ∀ v w : ℕ×ℕ, v∈ownPoints y M V p Q r → w∈ownPoints y M V p Q r →
        v≠w → 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
        |DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
          (DyadicSearchLaw.completed (ownProduct N n Q r C f v w))| ≤
        FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊*FifthRadialDensity.ρ N ⌊ownRadius N n Q r w⌋₊*
          exp (-(76*ShortDescent.rate N)) := by
  filter_upwards [ownSeparatedFromUnits rh grh C Cp,ownDensityFloor rh,coefficientPrices] with N ideal floor limits
  intro n Q r degree rough M V hQ hr b monic binary bd
  obtain ⟨large,small,σp,Hcap,R1,Rcap⟩ := limits
  with_reducible
    obtain ⟨s2,short⟩ := samplingPrimeAbove N Q large small hQ
    haveI : Fact Q.Prime := ⟨(fieldPrimeData hQ).1⟩
    have hr' : r∈Ioc (M/2) (3*M/4) := by simpa only [offsets] using hr
    have rp : 0<r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr').1
    have qo : Odd Q := (fieldPrimeData hQ).1.odd_of_ne_two (s2.trans_lt short).ne'
    have No : Odd N := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr (rough 2 Nat.prime_two s2))
    obtain ⟨c,e,anchor,digits,bits,evaluation,form⟩ := baseForBinary n Q r N rp (offsetLt hQ hr) qo No b binary bd
  refine ⟨c,e,anchor,digits,bits,evaluation,form,?_⟩
  intro P p y pIn pS yS v w hv hw distinct gap
  let f := fixed n Q r c e
  have anchor' : FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N := by
    rw [←degree]; exact anchor
  have digits' (j : ℕ) (jp : 0<j) (jd : j≤mainDegree N) : |(c j:ℝ)|≤(Q:ℝ)/2 :=
    digits j jp (degree ▸ jd)
  have units (z : ℕ×ℕ) (hz : z∈ownPoints y M V p Q r) :
      IsCoprime (FieldIncidences.evaluation f z) (FifthSourceUnit.step Q r z) := by
    with_reducible
      exact @ownBaseUnit n y M V P p Q r N (roughCutoff N) f pIn hQ hr pS yS short rough evaluation
        (form.symm ▸ binary) (form.symm ▸ monic) (form.symm ▸ bd) z hz
  with_reducible
    have idealBound := ideal n P p Q r y c e degree hQ hr pIn anchor' digits' bits v w hv hw
      (units v hv) (units w hw) distinct gap
    have dx := floor n P p Q r y degree hQ hr pIn v hv
    have dy := floor n P p Q r y degree hQ hr pIn w hw
  let F := ownProduct N n Q r C f v w
  let I := FibreWeights.mean (CoefficientLaw.raw (k:=n+2) (ShortScorePhysicalWidth.sigma N:ℝ)) F
  let T := DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2) (DyadicSearchLaw.completed F)
  have degreeSmall : n+2≤N.size := by omega
  have error : |T-I|≤2*exp (-((N.size:ℝ)^10)) := DyadicSearchLaw.originalSigned _ _ _ large σp degreeSmall F
    (ownProductBound N n Q r C f v w)
  change |I|≤_ at idealBound
  change |T|≤_
  have sum := (abs_add_le (T-I) I).trans (add_le_add error idealBound)
  rw [sub_add_cancel,add_comm] at sum
  exact sum.trans (@finiteAllowance N large Hcap R1 Rcap _ _ dx dy)


end FifthOwnSeparated
#print axioms FifthOwnSeparated.centeredDigits
#print axioms FifthOwnSeparated.baseForBinary
#print axioms FifthOwnSeparated.binaryTarget
#print axioms FifthOwnSeparated.ownSeparated
#print axioms FifthOwnSeparated.roughFiniteSeparated
