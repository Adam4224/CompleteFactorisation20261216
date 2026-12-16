module

public import RecognitionFrequencies
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Astra 6.2. Uniform concrete majorants used to substitute the rounded
recognition parameters. The elementary estimates also cover the smallest allowed radius. -/
noncomputable section
namespace RecognitionScale
open Real RecognitionMesh RecognitionFrequencies PrimeStripTransfer
open scoped Classical

theorem log2lower : (1:ℝ)/2≤Real.log 2 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at a
  linarith only [a]

theorem log2count (c : ℕ) : (Nat.log 2 c:ℝ)≤2*Real.log c := by
  rcases Nat.eq_zero_or_pos c with z|pos
  · simp [z]
  have p := Nat.pow_log_le_self 2 pos.ne'
  have realP : (2:ℝ)^(Nat.log 2 c)≤(c:ℝ) := by exact_mod_cast p
  have l := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) realP
  rw [Real.log_pow] at l
  nlinarith only [l,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 c))
    (show 0≤Real.log 2-1/2 by linarith only [log2lower])]

theorem polynomial {V T K : ℝ} (v₁ : 1≤V) (tz : 0≤T) (cap : T≤Real.exp (2*V))
    (kz : 0≤K) (c : ℕ) (range : (c:ℝ)≤Real.exp (2*V)) :
    3+2*K*(2+Real.log (2+T))+(Nat.log 2 c:ℝ)*Real.log c≤(16+8*K)*(V+1)^2 := by
  have vpos : 0≤V := by linarith
  have et := Real.one_le_exp (by linarith : 0≤2*V)
  have ex : 2+T≤3*Real.exp (2*V) := by linarith only [cap,et]
  have tl := Real.log_le_log (by linarith : 0<2+T) ex
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at tl
  have l₃ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have cl : Real.log c≤2*V := by
    rcases Nat.eq_zero_or_pos c with z|pos
    · simp [z,vpos]
    · simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr pos) range
  have lc := Real.log_natCast_nonneg c
  have ll := mul_le_mul (log2count c) cl lc (by linarith only [lc])
  have ln := mul_le_mul_of_nonneg_left cl (show 0≤4*V by linarith)
  have kk := mul_le_mul_of_nonneg_left (show 2+Real.log (2+T)≤4+2*V by linarith only [tl,l₃]) (show 0≤2*K by linarith)
  nlinarith only [ll,ln,kk,v₁,kz,mul_nonneg kz vpos,mul_nonneg kz (sq_nonneg V),sq_nonneg V]

theorem separation {V b : ℝ} (v₀ : 16≤V) (bv : b≤V) :
    2*Real.exp (2*b/5)≤Real.exp (2*V) := by
  calc
    2*Real.exp (2*b/5) = Real.exp (Real.log 2+2*b/5) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := Real.exp_le_exp.mpr ?_
  have two := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [v₀,bv,two]

theorem slow {V S E : ℝ} {k : ℕ} (v₁ : 1≤V) (kv : (k:ℝ)≤V) (big : 1024*(V+1)^2≤S)
    (e : E≤1/S^45) :
    128*(8*V)*k≤S^5 ∧ (k:ℝ)*E≤Real.log 2 := by
  have h : 1≤S := by nlinarith only [v₁,big,sq_nonneg V]
  have s₅ : S≤S^5 := by simpa using pow_le_pow_right₀ h (by decide : 1≤5)
  have sel : (2:ℝ)*k≤S := by nlinarith only [kv,v₁,big,sq_nonneg V]
  have thick : S≤S^45 := by simpa using pow_le_pow_right₀ h (by decide : 1≤45)
  have sPos : 0<S^45 := pow_pos (zero_lt_one.trans_le h) _
  constructor
  · apply le_trans _ s₅
    nlinarith only [mul_le_mul_of_nonneg_left kv (by linarith : 0≤V),v₁,big]
  · have x := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)
    apply x.trans
    rw [mul_one_div,div_le_iff₀ sPos]
    have bound := mul_le_mul_of_nonneg_right (show 1/2≤Real.log 2 by linarith only [log2lower]) sPos.le
    linarith only [bound,sel,thick]

theorem high {V L h : ℝ} {u : ℕ} (lp : 0<L)
    (low : Real.exp (-V/2)/(64*L)≤h) (up : L*Real.exp (2*V)/(4*Real.pi)≤(u:ℝ))
    (large : 1048576*L≤Real.exp V) : 16≤h^2*(u:ℝ) := by
  have pp := Real.pi_pos
  have a := mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤Real.exp (-V/2)/(64*L)) low 2)
    up (by positivity) (sq_nonneg h)
  apply le_trans _ a
  have eq : (Real.exp (-V/2)/(64*L))^2*(L*Real.exp (2*V)/(4*Real.pi))=
      Real.exp V/(16384*Real.pi*L) := by
    have t : (Real.exp (-V/2))^2*Real.exp (2*V)=Real.exp V := by
      rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;push_cast;ring
    calc
      _ = ((Real.exp (-V/2))^2*Real.exp (2*V))/(16384*Real.pi*L) := by field_simp [lp.ne',pp.ne'] <;> ring
      _ = _ := by rw [t]
  rw [eq,le_div_iff₀ (by positivity : 0<16384*Real.pi*L)]
  have pi4 : Real.pi<4 := Real.pi_lt_four
  nlinarith only [large,mul_le_mul_of_nonneg_right pi4.le lp.le]

theorem shifted {L w : ℝ} {k t : ℕ} (lp : 0<L) (wp : 2≤w) (tl : L/(4*Real.pi)≤(t:ℝ))
    (big : 64*L≤(2:ℝ)^k) :
    (1/w)^k*((L/(2*Real.pi))^2*(2/(t:ℝ)))≤1/16 := by
  have pp := Real.pi_pos
  have tt : 0<(t:ℝ) := (div_pos lp (by positivity)).trans_le tl
  have cu : 2/(t:ℝ)≤8*Real.pi/L := by
    rw [div_le_div_iff₀ tt lp]
    have s := (div_le_iff₀ (by positivity : 0<4*Real.pi)).mp tl
    linarith only [s]
  have p := pow_le_pow_left₀ (one_div_nonneg.mpr (by linarith : 0≤w))
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) wp) k
  rw [one_div_pow (2:ℝ)] at p
  have m := mul_le_mul p (mul_le_mul_of_nonneg_left cu (sq_nonneg (L/(2*Real.pi)))) (by positivity) (by positivity)
  apply m.trans
  have eq : (1/(2:ℝ)^k)*((L/(2*Real.pi))^2*(8*Real.pi/L))=(2*L)/(Real.pi*(2:ℝ)^k) := by
    field_simp [pp.ne',lp.ne'] <;> ring
  rw [eq,div_le_div_iff₀ (by positivity : 0<Real.pi*(2:ℝ)^k) (by norm_num)]
  have c := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (pow_nonneg (by norm_num : (0:ℝ)≤2) k)
  linarith only [big,c,lp]

theorem centred {V L h : ℝ} (vp : 0≤V) (lp : 0<L) (low : Real.exp (-V/3)/(4*L)≤h)
    (big : 64*L≤Real.exp (V/20)) : Real.exp (-39*V/100)≤h/16 := by
  have e := Real.exp_le_exp.mpr (by linarith : V/20≤39*V/100-V/3)
  have h₀ := mul_le_mul_of_nonneg_right (big.trans e) (Real.exp_pos (-39*V/100)).le
  rw [←Real.exp_add,show 39*V/100-V/3+-39*V/100= -V/3 by ring] at h₀
  have hh := (div_le_iff₀ (by positivity : 0<4*L)).mp low
  apply le_of_mul_le_mul_right (show Real.exp (-39*V/100)*(64*L)≤(h/16)*(64*L) from ?_) (by positivity)
  nlinarith only [h₀,hh]

end RecognitionScale
#print axioms RecognitionScale.polynomial
#print axioms RecognitionScale.high
#print axioms RecognitionScale.shifted
