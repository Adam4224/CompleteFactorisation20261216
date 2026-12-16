module

public import EllipticKroneckerPowers
public import EllipticEpsteinEuler
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Astra 6.2. Exact local generating series for the actual checked
prime-power counts, with an elementary conductor comparison at one. -/

noncomputable section
namespace EllipticKroneckerLocalSeries
open EllipticKroneckerPowers EllipticFundamentalRoots
open EllipticClassNumberGRH EllipticEpsteinEuler
open Finset Real
open scoped Classical BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 9000

def baseTail (c : ℚ) (x : ℝ) : ℝ :=
  if c=1 then 2*x/(1-x) else if c=0 then x else 0

def dyadicTail (D : ℤ) (x : ℝ) : ℝ :=
  x+2*x^2+(if D%8=1 then 4*x^3/(1-x) else 0)

def initialPoly (p a : ℕ) (x : ℝ) : ℝ :=
  ∑j∈range (2*a+1),(p:ℝ)^(j/2)*x^j

def shiftedEval (p a : ℕ) (x t : ℝ) : ℝ :=
  initialPoly p a x+(p:ℝ)^a*x^(2*a)*t

def modelEval (D : ℤ) (p a : ℕ) (x : ℝ) : ℝ :=
  if p=2 ∧ D%2≠0 ∧ 0<a then shiftedEval 2 (a-1) x (dyadicTail D x)
  else shiftedEval p a x (baseTail (primeSymbol D p) x)

private theorem baseBound (D : ℤ) (p k : ℕ) : expected D p k≤4 := by
  unfold expected
  split_ifs <;> decide

private theorem coreBound (D : ℤ) (k : ℕ) : oddCore D k≤4 := by
  unfold oddCore
  split_ifs <;> decide

private theorem shiftedBound (p a k : ℕ) (p1 : 1≤p) (core : ℕ→ℕ) (c : ∀k,core k≤4) :
    shifted p a k core≤p^a*4 := by
  unfold shifted
  split_ifs with h
  · have l : k/2≤a := by omega
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by omega)) l).trans
      (le_mul_of_one_le_right (Nat.zero_le _) (by decide))
  · exact Nat.mul_le_mul_left _ (c _)

private theorem coeffSummable {x : ℝ} (x0 : 0≤x) (x1 : x<1) (f : ℕ→ℕ) (M : ℕ)
    (h : ∀k,f k≤M) : Summable (fun k : ℕ=>(f k:ℝ)*x^k) := by
  refine Summable.of_nonneg_of_le (fun _=>by positivity) ?_
    ((summable_geometric_of_lt_one x0 x1).mul_left (M:ℝ))
  intro k
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h k) (pow_nonneg x0 _)

theorem baseTailEq (D : ℤ) (p : ℕ) {x : ℝ} (x0 : 0≤x) (x1 : x<1) :
    (∑'k : ℕ,(expected D p (k+1):ℝ)*x^(k+1))=baseTail (primeSymbol D p) x := by
  by_cases split : primeSymbol D p=1
  · unfold baseTail expected
    simp only [Nat.succ_ne_zero,if_false,split,if_true,Nat.cast_ofNat]
    have step (k : ℕ) : 2*x^(k+1)=(2*x)*x^k := by rw [pow_succ]; ring
    simp_rw [step]
    rw [tsum_mul_left,tsum_geometric_of_lt_one x0 x1,div_eq_mul_inv]
  by_cases ram : primeSymbol D p=0
  · have eq (k : ℕ) : (expected D p (k+1):ℝ)*x^(k+1)=if k=0 then x else 0 := by
      by_cases h : k=0 <;> simp [expected,split,ram,h]
    rw [baseTail,if_neg split,if_pos ram]
    simp_rw [eq]
    simp
  · unfold baseTail expected
    simp [split,ram]

theorem dyadicTailEq (D : ℤ) {x : ℝ} (x0 : 0≤x) (x1 : x<1) :
    (∑'k : ℕ,(oddCore D (k+1):ℝ)*x^(k+1))=dyadicTail D x := by
  let f (k : ℕ) := (oddCore D (k+1):ℝ)*x^(k+1)
  have summ : Summable f := (summable_nat_add_iff (f:=fun k : ℕ=>(oddCore D k:ℝ)*x^k) 1).mpr
    (coeffSummable x0 x1 (oddCore D) 4 (coreBound D))
  have h := (Summable.sum_add_tsum_nat_add (f:=f) 2 summ).symm
  change (∑'k,f k)=_ at h
  rw [h,dyadicTail]
  have front : (∑k∈range 2,f k)=x+2*x^2 := by
    norm_num [f,oddCore,sum_range_succ]
  rw [front]
  congr 1
  by_cases split : D%8=1
  · rw [if_pos split]
    have eq (k : ℕ) : f (k+2)=4*x^3*x^k := by
      have h3 : k+2+1=k+3 := by omega
      have c0 : k+2+1≠0 := by omega
      have c1 : k+2+1≠1 := by omega
      have c2 : k+2+1≠2 := by omega
      simp only [f,oddCore,c0,c1,c2,if_false,split,if_true,Nat.cast_ofNat,h3,pow_add]
      ring
    simp_rw [eq]
    rw [tsum_mul_left,tsum_geometric_of_lt_one x0 x1,div_eq_mul_inv]
  · rw [if_neg split]
    have eq (k : ℕ) : f (k+2)=0 := by
      have c0 : k+2+1≠0 := by omega
      have c1 : k+2+1≠1 := by omega
      have c2 : k+2+1≠2 := by omega
      simp [f,oddCore,c0,c1,c2,split]
    simp_rw [eq]
    simp

theorem shiftedEq (p a : ℕ) (p1 : 1≤p) {x : ℝ} (x0 : 0≤x) (x1 : x<1)
    (core : ℕ→ℕ) (c : ∀k,core k≤4) :
    (∑'k : ℕ,(shifted p a k core:ℝ)*x^k)=
      shiftedEval p a x (∑'j : ℕ,(core (j+1):ℝ)*x^(j+1)) := by
  let f (k : ℕ) := (shifted p a k core:ℝ)*x^k
  have S : Summable f := coeffSummable x0 x1 _ _ (fun k=>shiftedBound p a k p1 core c)
  have eq := (Summable.sum_add_tsum_nat_add (f:=f) (2*a+1) S).symm
  change (∑' k,f k)=_ at eq
  rw [eq,shiftedEval]
  have front : (∑k∈range (2*a+1),f k)=initialPoly p a x := by
    unfold initialPoly
    apply sum_congr rfl
    intro k mk
    have ok : k≤2*a := by have h := mem_range.mp mk; omega
    simp [f,shifted,ok]
  rw [front]
  congr 1
  have g (j : ℕ) : f (j+(2*a+1))=(p:ℝ)^a*x^(2*a)*((core (j+1):ℝ)*x^(j+1)) := by
    have big : ¬j+(2*a+1)≤2*a := by omega
    have id : j+(2*a+1)-2*a=j+1 := by omega
    have plus : j+(2*a+1)=2*a+(j+1) := by omega
    simp only [f,shifted,if_neg big,id,Nat.cast_mul,Nat.cast_pow]
    rw [plus,pow_add]
    ring
  simp_rw [g]
  rw [tsum_mul_left]

theorem localSeries (D : ℤ) (p a : ℕ) (p1 : 1≤p) {x : ℝ} (x0 : 0≤x) (x1 : x<1) :
    (∑'k : ℕ,(modelCounts D p a k:ℝ)*x^k)=modelEval D p a x := by
  by_cases branch : p=2 ∧ D%2≠0 ∧ 0<a
  · rw [modelEval,if_pos branch]
    simp only [modelCounts,if_pos branch]
    rw [shiftedEq 2 (a-1) (by decide) x0 x1 _ (coreBound D),dyadicTailEq D x0 x1]
  · rw [modelEval,if_neg branch]
    simp only [modelCounts,if_neg branch]
    rw [shiftedEq p a p1 x0 x1 _ (baseBound D p),baseTailEq D p x0 x1]

theorem prefixAtOne (p a : ℕ) (p0 : 0<p) :
    initialPoly p a ((p:ℝ)⁻¹)=1+2*∑j∈range a,((p:ℝ)⁻¹)^(j+1) := by
  have pz : (p:ℝ)≠0 := (Nat.cast_pos.mpr p0).ne'
  induction a with
  | zero => simp [initialPoly]
  | succ a ih =>
    have shape : 2*(a+1)+1=2*a+1+1+1 := by omega
    unfold initialPoly at ih ⊢
    rw [shape,sum_range_succ,sum_range_succ,ih,sum_range_succ (f:=fun j=>((p:ℝ)⁻¹)^(j+1))]
    have ia : (2*a+1)/2=a := by omega
    have ib : (2*a+1+1)/2=a+1 := by omega
    rw [ia,ib]
    have n (j k : ℕ) : (p:ℝ)^j*((p:ℝ)⁻¹)^(j+k)=((p:ℝ)⁻¹)^k := by
      rw [pow_add,←mul_assoc,←mul_pow,show (p:ℝ)*(p:ℝ)⁻¹=1 by field_simp [pz],one_pow,one_mul]
    have A : (p:ℝ)^a*((p:ℝ)⁻¹)^(2*a+1)=((p:ℝ)⁻¹)^(a+1) := by
      simpa only [show a+(a+1)=2*a+1 by omega] using n a (a+1)
    have B : (p:ℝ)^(a+1)*((p:ℝ)⁻¹)^(2*a+1+1)=((p:ℝ)⁻¹)^(a+1) := by
      simpa only [show a+1+(a+1)=2*a+1+1 by omega] using n (a+1) (a+1)
    rw [A,B]
    ring

private theorem windowSum {r : ℝ} (r1 : r≠1) (a : ℕ) :
    (∑j∈range a,r^(j+1))=(1-r^a)*r/(1-r) := by
  have rp : 1-r≠0 := sub_ne_zero.mpr r1.symm
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp [rp]
    ring

theorem shiftedAtOne (p a : ℕ) (p2 : 2≤p) (t : ℝ) :
    shiftedEval p a ((p:ℝ)⁻¹) t =
      1+(1-((p:ℝ)⁻¹)^a)*(2*((p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹))+((p:ℝ)⁻¹)^a*t := by
  have pl : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have pp := zero_lt_one.trans pl
  have r1 : ((p:ℝ)⁻¹)≠1 := by
    have h : (p:ℝ)⁻¹<(1:ℝ) := by rw [←one_div,div_lt_one pp]; exact pl
    exact h.ne
  have exp : (p:ℝ)^a*((p:ℝ)⁻¹)^(2*a)=((p:ℝ)⁻¹)^a := by
    rw [show 2*a=a+a by omega,pow_add,←mul_assoc,←mul_pow,show (p:ℝ)*(p:ℝ)⁻¹=1 by field_simp [pp.ne'],one_pow,one_mul]
  rw [shiftedEval,prefixAtOne p a (by omega),windowSum r1,exp]
  ring

theorem baseComparison (c : ℚ) {r : ℝ} (r0 : 0≤r) (r1 : r<1) :
    0≤baseTail c r ∧ baseTail c r≤2*r/(1-r) := by
  unfold baseTail
  split_ifs
  · exact ⟨div_nonneg (by positivity) (sub_nonneg.mpr r1.le),le_rfl⟩
  · refine ⟨r0,(le_div_iff₀ (sub_pos.mpr r1)).mpr ?_⟩
    nlinarith only [r0,sq_nonneg r]
  · exact ⟨le_rfl,div_nonneg (by positivity) (sub_nonneg.mpr r1.le)⟩

theorem limitingRatio (D : ℤ) (p a : ℕ) (p2 : 2≤p) (fd : fundamental D) :
    1+baseTail (primeSymbol D p) ((p:ℝ)⁻¹)≤modelEval D p a ((p:ℝ)⁻¹) := by
  let r := (p:ℝ)⁻¹
  have pp : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have r0 : 0≤r := by dsimp only [r]; positivity
  have r1 : r<1 := by dsimp only [r]; rw [←one_div,div_lt_one (zero_lt_one.trans pp)]; exact pp
  have compare (b : ℕ) (u v : ℝ) (uv : u≤v) (ut : u≤2*r/(1-r)) :
      1+u≤shiftedEval p b r v := by
    have rb : 0≤r^b := pow_nonneg r0 _
    have ru : r^b≤1 := by
      have e := pow_le_pow_left₀ r0 r1.le b
      simpa only [one_pow] using e
    rw [show shiftedEval p b r v=
       1+(1-r^b)*(2*r/(1-r))+r^b*v from shiftedAtOne p b p2 v]
    have A := mul_le_mul_of_nonneg_left uv rb
    have B := mul_le_mul_of_nonneg_left ut (sub_nonneg.mpr ru)
    nlinarith only [A,B]
  by_cases special : p=2 ∧ D%2≠0 ∧ 0<a
  · obtain ⟨pe,odd,ap⟩ := special
    have d1 : D%4=1 := by
      rcases fd.2 with h|⟨d,e,_⟩
      · exact h.1
      · exact (odd (by rw [e]; omega)).elim
    have base : baseTail (primeSymbol D p) r≤dyadicTail D r := by
      subst p
      dsimp only [r]
      by_cases d8 : D%8=1
      · norm_num [baseTail,dyadicTail,primeSymbol,odd,d8]
      · have d7 : D%8≠7 := by omega
        norm_num [baseTail,dyadicTail,primeSymbol,odd,d8,d7]
    have eq : modelEval D p a r=shiftedEval p (a-1) r (dyadicTail D r) := by
      rw [modelEval,if_pos ⟨pe,odd,ap⟩,←pe]
    rw [eq]
    exact compare _ _ _ base (baseComparison _ r0 r1).2
  · rw [modelEval,if_neg special]
    exact compare _ _ _ le_rfl (baseComparison _ r0 r1).2

end EllipticKroneckerLocalSeries

#print axioms EllipticKroneckerLocalSeries.localSeries
#print axioms EllipticKroneckerLocalSeries.limitingRatio
