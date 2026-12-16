module

public import EllipticGaussReduction

@[expose] public section

/-! Astra 6.2. The reduced chamber is a genuine set of representatives
for proper equivalence, including both boundary walls. -/

namespace EllipticGaussUnique
open EllipticReducedKronecker EllipticGaussReduction
set_option maxHeartbeats 4500000

theorem strictChamber {Δ a b c : ℤ} (r : reduced Δ (a,b,c)) : -a<b ∧ b≤a := by
  obtain ⟨_d,ap,_ac,absB,wall⟩ := r
  change |b|≤a at absB
  have w := abs_le.mp absB
  refine ⟨lt_of_le_of_ne w.1 ?_,w.2⟩
  intro e
  change 0<a at ap
  have hw : |b|=a := by rw [←e,abs_neg,abs_of_nonneg ap.le]
  have hh : 0≤b := wall (Or.inl hw)
  omega

def metric (x y : ℤ) : ℤ := (|x|- |y|)^2+|x| * |y|

private theorem metricLower (x y : ℤ) (nz : x≠0 ∨ y≠0) : 1≤metric x y := by
  by_cases x0 : x=0
  · subst x
    have y0 := nz.resolve_left (by simp)
    have sy : 0<y^2 := sq_pos_of_ne_zero y0
    have e : metric 0 y=y^2 := by simp [metric,neg_sq,sq_abs]
    omega
  by_cases y0 : y=0
  · subst y
    have sx : 0<x^2 := sq_pos_of_ne_zero x0
    have e : metric x 0=x^2 := by simp [metric,sq_abs]
    omega
  have xp : (1:ℤ)≤|x| := by have := abs_pos.mpr x0; omega
  have yp : (1:ℤ)≤|y| := by have := abs_pos.mpr y0; omega
  have xy := mul_le_mul xp yp (by decide : (0:ℤ)≤1) (abs_nonneg x)
  unfold metric
  linarith only [xy,sq_nonneg (|x|- |y|)]

theorem valueLower {Δ a b c : ℤ} (r : reduced Δ (a,b,c)) (x y : ℤ) :
    a*metric x y≤value (a,b,c) x y := by
  obtain ⟨_d,_ap,ac,absB,_wall⟩ := r
  change a≤c at ac
  change |b|≤a at absB
  have xy0 : 0≤|x| * |y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have smaller : |b*x*y|≤a*(|x| * |y|) := by
    rw [abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right absB xy0
  have lb : -(a*(|x| * |y|))≤b*x*y := (neg_le_neg smaller).trans (neg_abs_le _)
  have e : metric x y=x^2- |x| * |y|+y^2 := by
    unfold metric
    rw [show (|x|- |y|)^2+|x| * |y|=|x|^2- |x| * |y|+|y|^2 by ring,sq_abs,sq_abs]
  rw [e]
  change a*(x^2- |x| * |y|+y^2)≤a*x^2+b*x*y+c*y^2
  nlinarith only [lb,mul_le_mul_of_nonneg_right ac (sq_nonneg y)]

theorem minimum {Δ a b c : ℤ} (r : reduced Δ (a,b,c)) (x y : ℤ) (nz : x≠0 ∨ y≠0) :
    a≤value (a,b,c) x y := by
  have ap : 0<a := r.2.1
  have h := mul_le_mul_of_nonneg_left (metricLower x y nz) ap.le
  rw [mul_one] at h
  exact h.trans (valueLower r x y)

private theorem metricUpper {Δ a b c x y : ℤ} (r : reduced Δ (a,b,c))
    (hit : value (a,b,c) x y=a) : metric x y≤1 := by
  have p := valueLower r x y
  rw [hit] at p
  have ap : 0<a := r.2.1
  exact (mul_le_mul_iff_right₀ ap).mp (by simpa only [mul_one] using p)

theorem minimalCoordinates {Δ a b c x y : ℤ} (r : reduced Δ (a,b,c))
    (hit : value (a,b,c) x y=a) : |x|≤1 ∧ |y|≤1 := by
  have p := metricUpper r hit
  by_cases x0 : x=0
  · subst x
    have s : metric 0 y=y^2 := by simp [metric,neg_sq,sq_abs]
    rw [s] at p
    have yy : |y|≤1 := by
      by_contra hy
      have h : 2≤|y| := by omega
      have hh := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) h 2
      norm_num at hh
      omega
    simp [yy]
  by_cases y0 : y=0
  · subst y
    have s : metric x 0=x^2 := by simp [metric,sq_abs]
    rw [s] at p
    have xx : |x|≤1 := by
      by_contra hx
      have h : 2≤|x| := by omega
      have hh := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) h 2
      norm_num at hh
      omega
    simp [xx]
  have xp : (1:ℤ)≤|x| := by have := abs_pos.mpr x0; omega
  have yp : (1:ℤ)≤|y| := by have := abs_pos.mpr y0; omega
  have prod : |x| * |y|≤1 := by unfold metric at p; linarith only [p,sq_nonneg (|x|- |y|)]
  have xcmp := mul_le_mul_of_nonneg_left yp (abs_nonneg x)
  have ycmp := mul_le_mul_of_nonneg_right xp (abs_nonneg y)
  simp only [mul_one,one_mul] at xcmp ycmp
  exact ⟨xcmp.trans prod,ycmp.trans prod⟩

theorem equalWithTwoCoordinates {Δ a b c x y : ℤ} (r : reduced Δ (a,b,c))
    (hit : value (a,b,c) x y=a) (x0 : x≠0) (y0 : y≠0) :
    c=a ∧ b=a ∧ x+y=0 := by
  have copy := r
  obtain ⟨_d,ap,ac,ab,wall⟩ := copy
  change 0<a at ap
  change a≤c at ac
  change |b|≤a at ab
  obtain ⟨sx,sy⟩ := minimalCoordinates r hit
  have x1 : |x|=1 := by have := abs_pos.mpr x0; omega
  have y1 : |y|=1 := by have := abs_pos.mpr y0; omega
  have xx : x^2=1 := by rw [←sq_abs,x1,one_pow]
  have yy : y^2=1 := by rw [←sq_abs,y1,one_pow]
  change a*x^2+b*x*y+c*y^2=a at hit
  rw [xx,yy,mul_one,mul_one] at hit
  have bound : |b*x*y|=|b| := by rw [abs_mul,abs_mul,x1,y1,mul_one,mul_one]
  have bl := neg_abs_le (b*x*y)
  rw [bound] at bl
  have ca : c=a := by omega
  have beq : |b|=a := by omega
  have b0 : 0≤b := wall (Or.inl beq)
  rw [abs_of_nonneg b0] at beq
  refine ⟨ca,beq,?_⟩
  rw [beq,ca] at hit
  have prod : a*(x*y)= -a := by nlinarith only [hit]
  have neg : (x*y)= -1 := mul_left_cancel₀ ap.ne' (by rw [prod,mul_neg,mul_one])
  have sum : (x+y)^2=0 := by nlinarith only [xx,yy,neg]
  exact sq_eq_zero_iff.mp sum

theorem chamberResidue {a b b' k : ℤ} (a0 : 0<a) (bL : -a<b) (bH : b≤a)
    (nextL : -a<b') (nextH : b'≤a) (e : b'=b+2*a*k) : b'=b := by
  rcases lt_trichotomy k 0 with h|h|h
  · have bound : k≤ -1 := by omega
    have mm := mul_le_mul_of_nonneg_left bound (by omega : 0≤2*a)
    nlinarith only [bH,nextL,e,mm]
  · simpa only [h,mul_zero,add_zero] using e
  · have bound : 1≤k := by omega
    have mm := mul_le_mul_of_nonneg_left bound (by omega : 0≤2*a)
    nlinarith only [bL,nextH,e,mm]

theorem unique {Δ : ℤ} {q : Form} (B : Basis) (r : reduced Δ q)
    (r' : reduced Δ (changeForm q B)) : changeForm q B=q := by
  rcases q with ⟨a,b,c⟩
  have aL : a≤(changeForm (a,b,c) B).1 := minimum r _ _ (first_nonzero B)
  have back : value (changeForm (a,b,c) B) B.v (-B.y)=a := by
    rw [valueChange]
    have e : B.x*B.v+B.u*(-B.y)=1 := by linear_combination B.det
    rw [e,show B.y*B.v+B.v*(-B.y)=0 by ring]
    simp [value]
  rcases nEq : changeForm (a,b,c) B with ⟨A,C,E⟩
  have rA : reduced Δ (A,C,E) := by rwa [←nEq]
  have lower := minimum rA B.v (-B.y) (first_nonzero (inverse B))
  rw [←nEq,back] at lower
  rw [nEq] at aL
  change a≤A at aL
  have aEq : A=a := by omega
  subst A
  have nEq' : changeForm (a,b,c) B=(a,C,E) := nEq
  have vB : value (a,b,c) B.x B.y=a := by
    exact congrArg Prod.fst nEq'
  have bB : cross (a,b,c) B=C := congrArg (fun f : Form =>f.2.1) nEq'
  have D : C^2-4*a*E=b^2-4*a*c := rA.1.trans r.1.symm
  have ap : 0<a := r.2.1
  have ac : a≤c := r.2.2.1
  have aE : a≤E := rA.2.2.1
  obtain ⟨bL,bH⟩ := strictChamber r
  obtain ⟨CL,CH⟩ := strictChamber rA
  have cEq (squares : C^2=b^2) : E=c := by
    have prod : a*E=a*c := by rw [squares] at D; linarith only [D]
    exact mul_left_cancel₀ ap.ne' prod
  suffices close : C=b by
    have Ec := cEq (by rw [close])
    rw [close,Ec]
  by_cases y0 : B.y=0
  · have dt : B.x*B.v=1 := by simpa only [y0,zero_mul,sub_zero] using B.det
    have crossEq : C=b+2*a*(B.x*B.u) := by
      rw [←bB]
      simp only [cross,y0,zero_mul,add_zero, mul_zero, dt, mul_one]
      ring
    exact chamberResidue ap bL bH CL CH crossEq
  by_cases x0 : B.x=0
  · have dt : B.y*B.u= -1 := by
      have d := B.det
      rw [x0,zero_mul,zero_sub] at d
      omega
    have ca : c=a := by
      have eq : value (a,b,c) 0 B.y=c*B.y^2 := by simp [value]
      have yy : (1:ℤ)≤B.y^2 := by have := sq_pos_of_ne_zero y0; omega
      rw [x0,eq] at vB
      have compare := mul_le_mul_of_nonneg_left yy (by omega : 0≤c)
      nlinarith only [vB,ac,compare]
    have b0 : 0≤b := r.2.2.2.2 (Or.inr ca.symm)
    have crossEq : C= -b+2*a*(B.y*B.v) := by
      rw [←bB]
      simp only [cross,x0,zero_mul,mul_zero,zero_add, dt,mul_neg,mul_one,ca]
      ring
    by_cases ba : b=a
    · have adjusted : C=b+2*a*(B.y*B.v-1) := by rw [crossEq,ba]; ring
      exact chamberResidue ap bL bH CL CH adjusted
    · have p : C= -b := chamberResidue ap (by omega) (by omega) CL CH crossEq
      have eq := cEq (by rw [p,neg_sq])
      have cp : 0≤C := rA.2.2.2.2 (Or.inr (eq.trans ca).symm)
      omega
  obtain ⟨ca,equilateral,_direction⟩ := equalWithTwoCoordinates r vB x0 y0
  have eq : C^2≥a^2 := by
    rw [equilateral,ca] at D
    nlinarith only [D,mul_le_mul_of_nonneg_left aE ap.le]
  have Cabs : |C|≤a := rA.2.2.2.1
  have all : |C|=a := by
    by_contra neq
    have csmall : |C|<a := lt_of_le_of_ne Cabs neq
    have pos := mul_pos (sub_pos.mpr csmall) (add_pos_of_pos_of_nonneg ap (abs_nonneg C))
    rw [←sq_abs C] at eq
    nlinarith only [pos,eq]
  have cp : 0≤C := rA.2.2.2.2 (Or.inl all)
  rw [abs_of_nonneg cp] at all
  exact all.trans equilateral.symm

end EllipticGaussUnique

#print axioms EllipticGaussUnique.unique
