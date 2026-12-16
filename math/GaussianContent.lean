module

public import GaussianPair
public import PatternTail
public import FiniteExpectation

@[expose] public section

/-! Astra 6.2. Divisibility and large small-prime content for the
one-point Gaussian on its actual affine integer progression. The Gaussian
width may be smaller than the stride of the marked subprogression. -/
noncomputable section
namespace GaussianContent
open Finset GaussianFibres GaussianSlice FiniteExpectation
open scoped BigOperators Classical

theorem flatTwo : thetaError 2≤1/2 := by
  have p := Real.pi_gt_three
  have b := Real.add_one_le_exp (Real.pi*2^2)
  have r : Real.exp (-Real.pi*2^2)≤1/5 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [b,p])
  unfold thetaError
  rw [←mul_div_assoc]
  have denom : 0 < 1 - Real.exp (-Real.pi * (2:ℝ)^2) :=
    sub_pos.mpr (r.trans_lt (by norm_num))
  apply (div_le_iff₀ denom).mpr
  linarith only [r]

theorem wider {T V : ℝ} (tp : 0<T) (tv : T≤V) (x : ℝ) :
    gaussian T x≤gaussian V x := by
  have vp := tp.trans_le tv
  have smaller : |x/V|≤|x/T| := by
    rw [abs_div,abs_div,abs_of_pos tp,abs_of_pos vp]
    exact div_le_div_of_nonneg_left (abs_nonneg _) tp tv
  have sq := pow_le_pow_left₀ (abs_nonneg _) smaller 2
  rw [sq_abs,sq_abs] at sq
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left sq (neg_nonpos.mpr Real.pi_pos.le))

theorem anyStride (T H a c : ℝ) (tp : 0<T) (hp : 0<H) :
    Summable (weight T H a c) ∧ (∑'i,weight T H a c i)≤2*(T/H+2) := by
  let V := max T (2*H)
  have tv : T≤V := le_max_left _ _
  have wide : 2≤V/H := (le_div_iff₀ hp).mpr (le_max_right _ _)
  have ref := scaleBounds (tp.trans_le tv) hp a c
    ((thetaErrorAntitone (by norm_num : (0:ℝ)<2) wide).trans flatTwo)
  have dom (i : ℤ) : weight T H a c i≤weight V H a c i := wider tp tv _
  have sum := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) dom ref.1
  refine ⟨sum,((sum.tsum_le_tsum dom ref.1).trans ref.2.2).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (div_le_iff₀ hp).mpr
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left tp.le)

def value (a : ℤ) (h : ℕ) (i : ℤ) := a+(h:ℤ)*i
def hits (a : ℤ) (h k : ℕ) : Set ℤ := {i | (k:ℤ)∣value a h i}

def strideEquiv (a : ℤ) (h k : ℕ) (kp : 0<k) (cop : h.Coprime k) : ℤ ≃ hits a h k := by
  let u := h.gcdA k
  let v := h.gcdB k
  have bez : (h:ℤ)*u+(k:ℤ)*v=1 := by
    simpa only [cop.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab h k).symm
  have nz : (k:ℤ)≠0 := by exact_mod_cast kp.ne'
  exact {
    toFun := fun j => ⟨-a*u+(k:ℤ)*j,⟨a*v+(h:ℤ)*j,by dsimp only [value];linear_combination -a*bez⟩⟩
    invFun := fun z => (z.1+a*u)/(k:ℤ)
    left_inv := fun j => by
      change (-a*u+(k:ℤ)*j+a*u)/(k:ℤ)=j
      rw [show -a*u+(k:ℤ)*j+a*u=(k:ℤ)*j by ring,Int.mul_ediv_cancel_left _ nz]
    right_inv := fun ⟨i,hi⟩ => by
      obtain ⟨m,hm⟩ := hi
      change a+(h:ℤ)*i=(k:ℤ)*m at hm
      have d : (k:ℤ)∣i+a*u := ⟨u*m+i*v,by linear_combination u*hm-i*bez⟩
      apply Subtype.ext
      change -a*u+(k:ℤ)*((i+a*u)/(k:ℤ))=i
      rw [Int.mul_ediv_cancel' d];ring }

def w (a : ℤ) (h : ℕ) (T c : ℝ) := weight T (h:ℝ) (a:ℝ) c
def prob (a : ℤ) (h : ℕ) (T c : ℝ) (U : Set ℤ) :=
  (∑'i : U,w a h T c i.1)/(∑'i,w a h T c i)

theorem divisor (a : ℤ) (h k : ℕ) (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (T c : ℝ) (tp : 0<T) (flat : thetaError (T/h)≤1/2) :
    prob a h T c (hits a h k)≤4*((1:ℝ)/k+2*((h:ℝ)/T)) := by
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have kr : (0:ℝ)<k := Nat.cast_pos.mpr kp
  let H := (h:ℝ)*(k:ℝ)
  let a' := (a:ℝ)+(h:ℝ)*(-(a:ℝ)*(h.gcdA k:ℝ))
  have res := (anyStride T H a' c tp (mul_pos hr kr)).2
  have eq : (∑'i : hits a h k,w a h T c i.1)=∑'j : ℤ,weight T H a' c j := by
    rw [←(strideEquiv a h k kp cop).tsum_eq (fun i => w a h T c i.1)]
    apply tsum_congr;intro j
    change gaussian T ((a:ℝ)+(h:ℝ)*(((-a*h.gcdA k+(k:ℤ)*j):ℤ):ℝ)-c)=gaussian T (a'+H*(j:ℝ)-c)
    dsimp only [a',H];push_cast;congr 1;ring
  have den := (scaleBounds tp hr (a:ℝ) c flat).2.1
  have dp := (half_pos (div_pos tp hr)).trans_le den
  unfold prob;rw [eq]
  apply (div_le_iff₀ dp).mpr
  apply res.trans
  have price : 0≤4*((1:ℝ)/k+2*((h:ℝ)/T)) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left den price)
  dsimp only [H];apply le_of_eq;field_simp [hr.ne',kr.ne',tp.ne'];ring

theorem unionBound {α : Type*} (a : ℤ) (h : ℕ) (T c : ℝ) (S : Finset α)
    (A : α→Set ℤ) (B : Set ℤ) (ws : Summable (w a h T c))
    (cover : ∀i∈B,∃j∈S,i∈A j) :
    prob a h T c B≤∑j∈S,prob a h T c (A j) := by
  let v := w a h T c
  have pos (i : ℤ) : 0≤v i := (Real.exp_pos _).le
  have sum (j) (_ : j∈S) := ws.indicator (A j)
  have per (i : ℤ) : B.indicator v i≤∑j∈S,(A j).indicator v i := by
    have nz (j) (_ : j∈S) : 0≤(A j).indicator v i := by
      by_cases hi : i∈A j <;> simp [Set.indicator,hi,pos]
    by_cases hi : i∈B
    · obtain ⟨j,hj,hit⟩ := cover i hi
      have sub := single_le_sum nz hj
      rw [Set.indicator_of_mem hi]
      rwa [Set.indicator_of_mem hit] at sub
    · rw [Set.indicator_of_notMem hi];exact sum_nonneg nz
  have bound := (ws.indicator B).tsum_le_tsum per (summable_sum sum)
  rw [Summable.tsum_finsetSum sum] at bound
  unfold prob;simp only [_root_.tsum_subtype,←sum_div]
  exact div_le_div_of_nonneg_right bound (tsum_nonneg pos)

theorem scoreTail (a : ℤ) (h z U : ℕ) (hp : 0<h) (up : 0<U) (T c : ℝ) (tp : 0<T)
    (flat : thetaError (T/h)≤1/2) {t : ℝ} (tpos : 0<t) (t1 : t<1) :
    let Q := DeterminantExceptions.modulus z h
    prob a h T c {i | U<(value a h i).natAbs.gcd Q}≤
    4*((U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)+2*((U:ℝ)*z)*((h:ℝ)/T)) := by
  intro Q
  let S := PatternTail.band U z Q
  have good (w) (hw : w∈S) : 0<w ∧ h.Coprime w :=
    ⟨up.trans (mem_Ioc.mp (mem_filter.mp hw).1).1,
      Nat.Coprime.coprime_dvd_right (mem_filter.mp hw).2 (DeterminantExceptions.modulusCoprime z h)⟩
  have cover (i) (hi : U<(value a h i).natAbs.gcd Q) :
      ∃k∈S,i∈hits a h k := by
    have sm := Nat.mem_smoothNumbers_of_dvd (DeterminantExceptions.modulusSmooth z h)
      (Nat.gcd_dvd_right (value a h i).natAbs Q)
    obtain ⟨k,kg,ku,kz⟩ := PatternTail.crossing up hi sm
    exact ⟨k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ku,kz⟩,kg.trans (Nat.gcd_dvd_right _ Q)⟩,
      Int.natCast_dvd.mpr (kg.trans (Nat.gcd_dvd_left _ Q))⟩
  have ws := (scaleBounds tp (Nat.cast_pos.mpr hp) (a:ℝ) c flat).1
  apply (unionBound a h T c S (hits a h) _ ws cover).trans
  apply (sum_le_sum (fun k hk => divisor a h k hp (good k hk).1 (good k hk).2 T c tp flat)).trans
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add (PatternTail.reciprocalTail U z Q up (DeterminantExceptions.modulusSmooth z h) tpos t1)
  have card : (S.card:ℝ)≤(U:ℝ)*z := by exact_mod_cast PatternTail.bandCard U z Q
  nlinarith only [mul_le_mul_of_nonneg_right card (div_nonneg (Nat.cast_nonneg h) tp.le)]

end GaussianContent
#print axioms GaussianContent.divisor
#print axioms GaussianContent.scoreTail
