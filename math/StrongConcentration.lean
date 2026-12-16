module

public import FiniteExpectation

@[expose] public section

/-! Astra 6.2. Diagonal, small-angle and signed two-point contributions to
the true conditional mean and variance. Point tests all use the same tape. -/
noncomputable section
namespace StrongConcentration
open Finset FiniteExpectation Real
open scoped BigOperators Classical

variable {α Ω : Type*} [DecidableEq α]
def total (P : Finset α) (f : α→Ω→ℝ) (ω : Ω) := ∑i∈P,f i ω
def thinCount (P : Finset α) (thin : α→Finset α) := ∑ i∈P,(P.filter (· ∈ thin i)).card

theorem pairEnergy (p : Law Ω) (P : Finset α) (thin : α→Finset α) (c : α→ℝ) (r : α→Ω→ℝ)
    (A B E C τ : ℝ) (bz : 0≤B) (ez : 0≤E) (tz : 0≤τ)
    (reference : ∀i∈P,0≤c i ∧ c i≤C)
    (diag : ∀i∈P,p.mean (fun ω => r i ω*r i ω)≤A*c i)
    (near : ∀i∈P,∀j∈P,i≠j → j∈thin i →
      p.mean (fun ω => r i ω*r j ω)≤B*(c i*c j)+τ)
    (far : ∀i∈P,∀j∈P,i≠j → j∉thin i →
      p.mean (fun ω => r i ω*r j ω)≤E*(c i*c j)) :
    p.mean (fun ω => (total P r ω)^2) ≤ A*(∑i∈P,c i) +
      (B*C^2+τ)*thinCount P thin + E*(∑i∈P,c i)^2 := by
  let cap := B*C^2+τ
  have capz : 0≤cap := add_nonneg (mul_nonneg bz (sq_nonneg _)) tz
  have per (i) (hi : i∈P) (j) (hj : j∈P) :
      p.mean (fun ω => r i ω*r j ω) ≤
      ((if j=i then A*c i else 0)+(if j∈thin i then cap else 0))+E*(c i*c j) := by
    have ex := mul_nonneg ez (mul_nonneg (reference i hi).1 (reference j hj).1)
    by_cases same : j=i
    · subst j
      simp only [if_true]
      exact (diag i hi).trans (le_add_of_nonneg_right (show 0≤(if i∈thin i then cap else 0)+E*(c i*c i) by
        split <;> linarith) |>.trans_eq (by ring))
    · simp only [if_neg same,zero_add]
      by_cases member : j∈thin i
      · rw [if_pos member]
        have cc : c i*c j≤C^2 := by
          rw [pow_two]
          exact mul_le_mul (reference i hi).2 (reference j hj).2 (reference j hj).1
            ((reference i hi).1.trans (reference i hi).2)
        exact (near i hi j hj (Ne.symm same) member).trans
          ((add_le_add_left (mul_le_mul_of_nonneg_left cc bz) τ).trans (le_add_of_nonneg_right ex))
      · simpa only [if_neg member,zero_add] using far i hi j hj (Ne.symm same) member
  have sum := sum_le_sum (fun i hi => sum_le_sum (fun j hj => per i hi j hj))
  have edge (i) : ∑ j∈P,(if j∈thin i then cap else 0)=cap*((P.filter (·∈thin i)).card:ℝ) := by
    rw [←sum_filter];simp only [sum_const,nsmul_eq_mul,mul_comm cap]
  have diagSum (i) (hi : i∈P) : (∑ j∈P,if j=i then A*c i else 0)=A*c i := by simp [hi]
  have cs : ∑ i∈P,∑ j∈P,E*(c i*c j)=E*(∑i∈P,c i)^2 := by
    let m := ∑i∈P,c i
    have next (i) : ∑ j∈P,E*(c i*c j)=(E*c i)*m := by
      dsimp [m];rw [mul_sum];apply sum_congr rfl;intro j _;ring
    simp_rw [next]
    rw [←sum_mul,←mul_sum]
    dsimp [m]; ring
  rw [show p.mean (fun ω => (total P r ω)^2)=_ from p.mean_square P r]
  apply sum.trans_eq
  simp only [sum_add_distrib,edge,cs]
  rw [sum_congr rfl diagSum,←mul_sum,←mul_sum]
  simp only [thinCount,Nat.cast_sum,cap]

theorem residual (P : Finset α) (f u : α→Ω→ℝ) :
    (fun ω => total P f ω-total P u ω)=total P (fun i ω => f i ω-u i ω) := by
  funext ω; simp only [total,sum_sub_distrib]

theorem proxyMoment (p : Law Ω) (P : Finset α) (c : α→ℝ) (u : α→Ω→ℝ) (k : ℕ) (η : ℝ)
    (cp : ∀i∈P,0<c i) (mp : 0<∑i∈P,c i)
    (one : ∀i∈P,p.mean (fun ω => |u i ω/c i-1|^k)≤η^k) :
    p.mean (fun ω => |(total P u ω-(∑i∈P,c i))/(∑i∈P,c i)|^k)≤η^k := by
  let m := ∑i∈P,c i
  let q := Law.normalized P c (fun i hi => (cp i hi).le) mp
  have eq (ω) : q.mean (fun i => u i ω/c i-1) = (total P u ω-m)/m := by
    change (∑ i∈P,(c i/m)*(u i ω/c i-1))=_
    have e (i) (hi : i∈P) : (c i/m)*(u i ω/c i-1)=(u i ω-c i)/m := by
      field_simp [(cp i hi).ne',mp.ne'] <;> ring
    rw [sum_congr rfl e,←sum_div,sum_sub_distrib];rfl
  calc
    _ = p.mean (fun ω => |q.mean (fun i => u i ω/c i-1)|^k) := by apply p.congr;intro i _;rw [eq]
    _ ≤ p.mean (fun ω => q.mean (fun i => |u i ω/c i-1|^k)) := p.mono (fun ω _ => q.abs_jensen k _)
    _ = q.mean (fun i => p.mean (fun ω => |u i ω/c i-1|^k)) := p.swap q _
    _ ≤ q.mean (fun _ => η^k) := q.mono (fun i hi => one i hi)
    _ = _ := q.mean_const _

theorem meanFromSquare (p : Law Ω) (f : Ω→ℝ) {a : ℝ} (az : 0≤a)
    (moment : p.mean (fun i => (f i)^2)≤a^2) : |p.mean f|≤a := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) az (by decide : 2≠0)).mp
  exact (p.abs_jensen 2 f).trans (by simpa only [sq_abs] using moment)

theorem addSquare (p : Law Ω) (f g : Ω→ℝ) {a b : ℝ} (az : 0≤a) (bz : 0≤b)
    (af : p.mean (fun i => (f i)^2)≤a^2) (bg : p.mean (fun i => (g i)^2)≤b^2) :
    p.mean (fun i => (f i+g i)^2)≤(a+b)^2 := by
  have cross := (p.cs f g).trans (mul_le_mul ((Real.sqrt_le_left az).mpr af)
    ((Real.sqrt_le_left bz).mpr bg) (Real.sqrt_nonneg _) az)
  have split (i) : (f i+g i)^2=(f i)^2+2*(f i*g i)+(g i)^2 := by ring
  calc
    _ = p.mean (fun i => (f i)^2)+2*p.mean (fun i => f i*g i)+p.mean (fun i => (g i)^2) := by
      simp only [split,Law.mean_add,Law.mean_scale]
    _ ≤ _ := by nlinarith only [af,bg,cross]

/-- The true conditional mean is derived from the same finite field law. -/
theorem centered (p : Law Ω) (Z V : Ω→ℝ) {a b : ℝ} (az : 0≤a) (bz : 0≤b)
    (k : ℕ) (kp : 0<k) (small : a+b≤1/8)
    (err : p.mean (fun i => (Z i-V i)^2)≤a^2)
    (proxy : p.mean (fun i => |V i-1|^(2*k))≤b^(2*k)) :
    let μ := p.mean Z
    |μ-1|≤a+b ∧
    p.prob (fun i => μ/2 < |Z i-μ|) ≤ 64*a^2+(8*b)^(2*k) ∧
    p.mean (fun i => (Z i/μ)^2) ≤ ((1+(a+b))/(1-(a+b)))^2 := by
  intro μ
  let Δ (i) := Z i-V i
  let v (i) := V i-1
  have second : p.mean (fun i => (v i)^2)≤b^2 := by
    apply (pow_le_pow_iff_left₀ (p.mean_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _) kp.ne').mp
    apply (p.jensen k (fun i => (v i)^2) (fun _ _ => sq_nonneg _)).trans
    simpa only [pow_mul,sq_abs,v] using proxy
  have first := meanFromSquare p Δ az err
  have shift := meanFromSquare p v bz second
  have meanΔ : p.mean Δ=μ-p.mean V := p.mean_sub _ _
  have meanV : p.mean v=p.mean V-1 := (p.mean_sub V (fun _ => 1)).trans (by rw [p.mean_const])
  rw [meanΔ] at first
  rw [meanV] at shift
  have near : |μ-1|≤a+b := (abs_sub_le μ (p.mean V) 1).trans (add_le_add first shift)
  refine ⟨near,?_,?_⟩
  · have event (i) (_ : i∈p.support) (large : μ/2 < |Z i-μ|) :
        (1/8:ℝ) < |Δ i| ∨ (1/8:ℝ) < |v i| := by
      by_contra no
      push_neg at no
      have triangle := (abs_sub_le (Z i) (V i) μ).trans (add_le_add_right (abs_sub_le (V i) 1 μ) _)
      rw [abs_sub_comm 1 μ] at triangle
      change |Z i-V i|≤_ ∧ |V i-1|≤_ at no
      have low := (abs_le.mp near).1
      linarith only [triangle,near,no.1,no.2,small,low,large]
    have ta := p.markov Δ (show (0:ℝ)<1/8 by norm_num) 2
    have tb := p.markov v (show (0:ℝ)<1/8 by norm_num) (2*k)
    have boundA : p.mean (fun i => |Δ i|^2)/(1/8)^2≤64*a^2 := by
      simp only [sq_abs]
      have e : p.mean (fun i => (Δ i)^2)≤a^2 := err
      norm_num
      linarith only [e]
    have boundB : p.mean (fun i => |v i|^(2*k))/(1/8)^(2*k)≤(8*b)^(2*k) := by
      apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<1/8) _)).2
      apply proxy.trans_eq
      rw [←mul_pow];ring_nf
    exact (p.prob_mono event).trans ((p.union _ _).trans
      (add_le_add (ta.trans boundA) (tb.trans boundB)))
  · have Mz : 0<1-(a+b) := by linarith only [small]
    have low : 1-(a+b)≤μ := by linarith only [(abs_le.mp near).1]
    have vd : p.mean (fun i => (Δ i+v i)^2)≤(a+b)^2 :=
      addSquare p Δ v az bz err second
    have base : p.mean (fun _ => (1:ℝ)^2) ≤ 1^2 := (p.mean_const (1^2)).le
    have z2 := addSquare p (fun _ => (1:ℝ)) (fun i => Δ i+v i) zero_le_one
      (add_nonneg az bz) base vd
    have eq (i) : 1+(Δ i+v i)=Z i := by dsimp [Δ,v];ring
    simp only [eq] at z2
    have sq : p.mean (fun i => (Z i/μ)^2)=p.mean (fun i => (Z i)^2)/μ^2 := by
      simp only [div_pow,Law.mean,←mul_div_assoc,←sum_div]
    rw [sq,div_pow]
    exact (div_le_div_of_nonneg_right z2 (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos Mz) (pow_le_pow_left₀ Mz.le low 2))

/-- D = q^8, so q ≥ 8 is exactly D ≥ 2^24.  All budget
arithmetic then uses integer powers, including D^(-7B/2). -/
theorem powers {q : ℝ} (q8 : 8≤q) {B : ℕ} (bp : 0<B) :
    let a := 1/q^(28*B)
    let b := 1/q^2
    a+b≤1/8 ∧ 64*a^2+(8*b)^(1000*B)≤1/(q^8)^(6*B) := by
  intro a b
  have qp : 0<q := by linarith
  have qo : 1≤q := by linarith
  have q64 : (64:ℝ)≤q^2 := by nlinarith only [q8,sq_nonneg (q-8)]
  have m2 : q^2≤q^(28*B) := pow_le_pow_right₀ qo (by omega)
  have eq (n k : ℕ) : q^(n+k)=q^n*q^k := pow_add _ _ _
  have big : (128:ℝ)≤q^(8*B) := by
    have tmp : q^3≤q^(8*B) := pow_le_pow_right₀ qo (by omega)
    have base := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8) q8 3
    norm_num at base;linarith
  have two : (2:ℝ)≤q^(952*B) := by
    have tmp : q^1≤q^(952*B) := pow_le_pow_right₀ qo (by omega)
    simp only [pow_one] at tmp
    linarith
  have asmall : a≤1/64 := one_div_le_one_div_of_le (by norm_num) (q64.trans m2)
  have bsmall : b≤1/64 := one_div_le_one_div_of_le (by norm_num) q64
  refine ⟨by linarith only [asmall,bsmall],?_⟩
  have da : 64*a^2≤(1/2)/q^(48*B) := by
    change 64*(1/q^(28*B))^2≤_
    rw [one_div_pow,←pow_mul,show 28*B*2=48*B+8*B by omega,eq]
    have d := pow_pos qp (48*B)
    have e := pow_pos qp (8*B)
    rw [show 64*(1/(q^(48*B)*q^(8*B)))=64/(q^(48*B)*q^(8*B)) by ring,
      show 1/2/q^(48*B)=1/(2*q^(48*B)) by ring,
      div_le_div_iff₀ (mul_pos d e) (mul_pos (by norm_num) d)]
    nlinarith only [mul_nonneg d.le (sub_nonneg.mpr big)]
  have per : 8*b≤1/q := by
    change 8*(1/q^2)≤1/q
    rw [show 8*(1/q^2)=8/q^2 by ring,div_le_div_iff₀ (sq_pos_of_pos qp) qp]
    nlinarith only [mul_nonneg qp.le (sub_nonneg.mpr q8)]
  have db : (8*b)^(1000*B)≤(1/2)/q^(48*B) := by
    apply (pow_le_pow_left₀ (mul_nonneg (by norm_num) (one_div_nonneg.mpr (sq_nonneg _))) per _).trans
    rw [one_div_pow,show 1000*B=48*B+952*B by omega,eq]
    have d := pow_pos qp (48*B)
    have e := pow_pos qp (952*B)
    rw [show 1/2/q^(48*B)=1/(2*q^(48*B)) by ring,
      div_le_div_iff₀ (mul_pos d e) (mul_pos (by norm_num) d)]
    nlinarith only [mul_nonneg d.le (sub_nonneg.mpr two)]
  rw [← pow_mul,show 8*(6*B)=48*B by omega]
  exact (add_le_add da db).trans_eq (by ring)

theorem count (p : Law Ω) (P : Finset α) (thin : α→Finset α) (c : α→ℝ) (f u : α→Ω→ℝ)
    (q : ℝ) (q8 : 8≤q) (B : ℕ) (bp : 0<B) (A K E C τ : ℝ)
    (kz : 0≤K) (ez : 0≤E) (tz : 0≤τ)
    (reference : ∀i∈P,0<c i ∧ c i≤C) (mp : 0<∑i∈P,c i)
    (one : ∀i∈P,p.mean (fun ω => |u i ω/c i-1|^(1000*B))≤(1/q^2)^(1000*B)) :
    let r := fun i ω => f i ω-u i ω
    let m := ∑i∈P,c i
    let Z := total P f
    let μ := p.mean Z
    (∀i∈P,p.mean (fun ω => r i ω*r i ω)≤A*c i) →
    (∀i∈P,∀j∈P,i≠j → j∈thin i → p.mean (fun ω => r i ω*r j ω)≤K*(c i*c j)+τ) →
    (∀i∈P,∀j∈P,i≠j → j∉thin i → p.mean (fun ω => r i ω*r j ω)≤E*(c i*c j)) →
    A*m+(K*C^2+τ)*thinCount P thin+E*m^2 ≤ m^2/q^(56*B) →
    p.prob (fun ω => μ/2 < |Z ω-μ|)≤1/(q^8)^(6*B) ∧
      p.mean (fun ω => (Z ω/μ)^2)≤(9/7:ℝ)^2 := by
  intro r m Z μ diagonal near far budget
  let a := 1/q^(28*B)
  let b := 1/q^2
  let Y := fun ω => Z ω/m
  let V := fun ω => total P u ω/m
  have qp : 0<q := by linarith
  have az : 0≤a := one_div_nonneg.mpr (pow_nonneg qp.le _)
  have bz : 0≤b := one_div_nonneg.mpr (sq_nonneg _)
  have sub : ∀ω,Z ω-total P u ω=total P r ω := congrFun (residual P f u)
  have res := (pairEnergy p P thin c r A K E C τ kz ez tz
    (fun i hi => ⟨(reference i hi).1.le,(reference i hi).2⟩) diagonal near far).trans budget
  have scale (F : Ω→ℝ) (v : ℝ) : p.mean (fun ω => F ω/v) = p.mean F/v := by
    simp only [Law.mean,←mul_div_assoc,←sum_div]
  have err : p.mean (fun ω => (Y ω-V ω)^2) ≤ a^2 := by
    have per (ω) : (Y ω-V ω)^2=(total P r ω)^2/m^2 := by
      dsimp only [Y,V];rw [←sub_div,sub,div_pow]
    simp_rw [per,scale]
    have base := div_le_div_of_nonneg_right res (sq_nonneg m)
    apply base.trans_eq
    have da : a^2=1/q^(56*B) := by dsimp only [a];rw [one_div_pow,←pow_mul];congr 2;omega
    rw [da]
    field_simp [show m ≠ 0 from mp.ne',qp.ne'] <;> ring
  have proxy := proxyMoment p P c u (1000*B) b (fun i hi => (reference i hi).1) mp one
  have Vsub (ω) : V ω-1=(total P u ω-m)/m := by
    dsimp only [V]
    field_simp [show m ≠ 0 from mp.ne'] <;> ring
  have budgets := powers q8 bp
  have k : 0<500*B := by omega
  have sharp := centered p Y V az bz (500*B) k budgets.1 err (by
    rw [show 2*(500*B)=1000*B by omega];simp_rw [Vsub];exact proxy)
  change |p.mean Y-1|≤a+b ∧ _ at sharp
  have meanZ : p.mean Y=μ/m := scale Z m
  have event (ω) : μ/2 < |Z ω-μ| ↔ p.mean Y/2 < |Y ω-p.mean Y| := by
    rw [meanZ];dsimp only [Y]
    rw [←sub_div,abs_div,abs_of_pos mp,show μ/m/2=μ/2/m by ring,div_lt_div_iff_of_pos_right mp]
  refine ⟨(p.prob_mono (fun ω _ => (event ω).mp)).trans ?_,?_⟩
  · apply sharp.2.1.trans
    simpa only [show 2*(500*B)=1000*B by omega] using budgets.2
  · have den : 0<1-(a+b) := by linarith only [budgets.1]
    have scaled (ω) : (Z ω/μ)^2=(Y ω/p.mean Y)^2 := by
      rw [meanZ];dsimp only [Y];rw [div_div_div_cancel_right₀ (show m≠0 from mp.ne')]
    simp_rw [scaled]
    apply sharp.2.2.trans
    apply pow_le_pow_left₀ (div_nonneg (by linarith only [az,bz]) den.le)
    apply (div_le_iff₀ den).2
    linarith only [budgets.1]

theorem printedTail {D x : ℝ} {B : ℕ} (hp : 2≤D) (bp : 0<B)
    (bound : x≤2/D^(6*B)) : x≤1/D^(3*B) := by
  have dq : 1≤D := by linarith
  have p : 0<D^(3*B) := pow_pos (by linarith) _
  have t : 2≤D^(3*B) := by
    have l := pow_le_pow_right₀ dq (show 1≤3*B by omega)
    simpa only [pow_one] using hp.trans (by simpa only [pow_one] using l)
  apply bound.trans
  rw [show 6*B=3*B+3*B by omega,pow_add,div_le_div_iff₀ (mul_pos p p) p,one_mul]
  exact mul_le_mul_of_nonneg_right t p.le

end StrongConcentration
#print axioms StrongConcentration.pairEnergy
#print axioms StrongConcentration.proxyMoment
#print axioms StrongConcentration.centered
#print axioms StrongConcentration.powers
#print axioms StrongConcentration.count
#print axioms StrongConcentration.printedTail
