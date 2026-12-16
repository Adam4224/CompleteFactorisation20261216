module

public import MangoldtPerron
public import PerronStrip
public import SmoothFromMangoldt

@[expose] public section

/-! Astra 6.2. The weaker shifted Mangoldt bound needed in equation (9)
follows from a holomorphic continuation of the genuine logarithmic derivative
and its local size estimate a fixed distance to the right of the critical line. -/
noncomputable section
namespace MangoldtStrip
open Complex (I)
open Set MeasureTheory CharacterPhases EulerCutoff SmoothPrefixTransfer
open PerronKernel SmoothPerron MangoldtPerron EulerPrimeShells
open scoped Classical BigOperators

def d : ℝ := eta/8
def left : ℝ := 1/2+d
def growthConst : ℝ := 1+Real.log 8+1/d

def Source (C : ℝ) : Prop := ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ →
  ∃G : ℂ→ℂ,(∀s:ℂ,s.re∈Icc left 2 → DifferentiableAt ℂ G s) ∧
    (∀s:ℂ,s.re=2 → G s=logDer χ s) ∧
    (∀s:ℂ,s.re∈Icc left 2 → ‖G s‖≤C*Real.log ((m:ℝ)*(2+|s.im|)))

theorem dpos : 0<d := by norm_num [d,eta]
theorem sizeOne {m : ℕ} (mp : 0<m) (t : ℝ) : 1≤size m t := by
  have m₁ : 1≤(m:ℝ) := by exact_mod_cast mp
  have r : 1≤(m:ℝ)*(2+|t|) := one_le_mul_of_one_le_of_one_le m₁ (by linarith only [_root_.abs_nonneg t])
  unfold size;linarith only [Real.log_nonneg r]
theorem growthPos : 0≤growthConst := by
  dsimp only [growthConst];have := Real.log_nonneg (by norm_num : (1:ℝ)≤8);have := dpos;positivity

theorem logShift {m : ℕ} (mp : 0<m) (t v : ℝ) :
    Real.log ((m:ℝ)*(2+|2*Real.pi*v+t|))≤(growthConst*size m t)*(weight v)^d := by
  let q := (m:ℝ)*(2+|t|)
  let U := size m t
  let V := (weight v)^d
  have mq : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have qp : 0<q := by dsimp only [q];positivity
  have U₁ : 1≤U := sizeOne mp _
  have w₁ : 1≤weight v := by dsimp only [weight];linarith only [_root_.abs_nonneg v]
  have V₁ : 1≤V := Real.one_le_rpow w₁ dpos.le
  have ang := abs_add_le (2*Real.pi*v) t
  rw [abs_mul,_root_.abs_of_pos (by positivity : 0<2*Real.pi)] at ang
  have major : (m:ℝ)*(2+|2*Real.pi*v+t|)≤q*8*weight v := by
    dsimp only [q,weight]
    have pi : 2*Real.pi≤8 := by linarith only [Real.pi_le_four]
    have x := mul_le_mul_of_nonneg_right pi (_root_.abs_nonneg v)
    have y : 2+|2*Real.pi*v+t|≤(2+|t|)*(8*(1+|v|)) := by
      nlinarith only [ang,x,_root_.abs_nonneg t,_root_.abs_nonneg v,mul_nonneg (_root_.abs_nonneg t) (_root_.abs_nonneg v)]
    convert mul_le_mul_of_nonneg_left y mq.le using 1;ring
  have logs := Real.log_le_log (by positivity) major
  rw [Real.log_mul (mul_pos qp (by norm_num)).ne' (weightPos v).ne',Real.log_mul qp.ne' (by norm_num)] at logs
  have h₁ : Real.log q≤U*V := by
    have uv := le_mul_of_one_le_right (zero_le_one.trans U₁) V₁
    change Real.log q≤(2+Real.log q)*V
    change 2+Real.log q≤(2+Real.log q)*V at uv
    linarith only [uv]
  have cpos := Real.log_nonneg (by norm_num : (1:ℝ)≤8)
  have h₂ := le_mul_of_one_le_right cpos (one_le_mul_of_one_le_of_one_le U₁ V₁)
  have h₃ := Real.log_le_rpow_div (weightPos v).le dpos
  have h₄ := mul_le_mul_of_nonneg_right U₁ (div_nonneg (zero_le_one.trans V₁) dpos.le)
  change Real.log (weight v)≤V/d at h₃
  change _≤(1+Real.log 8+1/d)*U*V
  simp only [one_mul] at h₄
  exact (logs.trans (add_le_add (add_le_add h₁ h₂) (h₃.trans h₄))).trans_eq (by ring)

theorem shiftedPrefix {m : ℕ} (χ : Character m) (t : ℝ) {n : ℕ} (np : 0<n) {G : ℂ→ℂ} {W : ℝ} (wz : 0≤W)
    (hol : ∀s:ℂ,s.re∈Icc left 2 → DifferentiableAt ℂ G s)
    (eq : ∀v,G (PerronRamp.slope 2 v)=logDer χ (point t v))
    (growth : ∀x∈Icc left 2,∀v,‖G (PerronRamp.slope x v)‖≤W*(weight v)^d) :
    ‖mangoldtPrefix χ t n‖≤((4*8^(2*d))*(2/d))*W*((n+1:ℕ):ℝ)^(left+2*d) := by
  have a₀ : 0≤Real.log ((n+1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have delta := sub_pos.mp ((one_div_pos.mpr (show 0<((n+1:ℕ):ℝ) by positivity)).trans_le (incLower np))
  have half : 1/2≤left := by norm_num [left,d,eta]
  have so : left≤2 := by norm_num [left,d,eta]
  have two : 2*d≤1 := by norm_num [d,eta]
  have cross := PerronStrip.move G half so dpos two wz a₀ delta hol growth
  apply integralEstimate _ _ np half dpos two wz (growth left ⟨le_rfl,so⟩)
  rw [←cross];simp_rw [eq]
  exact MangoldtPerron.sharp χ t np

theorem weak {C : ℝ} (cz : 0≤C) (src : Source C) :
    ∃A : ℝ,0≤A ∧ ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ →
    ∀(t : ℝ) (n : ℕ),2≤n → ‖mangoldtPrefix χ t n‖≤(A*size m t)*(n:ℝ)^tau := by
  let k := (4*(8:ℝ)^(2*d))*(2/d)
  have kz : 0≤k := by dsimp only [k];have := dpos;positivity
  refine ⟨2*k*C*growthConst,mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) kz) cz) growthPos,?_⟩
  intro m mp χ non pr t n n₂
  obtain ⟨G,hol,eq,bd⟩ := src m mp χ non pr
  let Z := fun s : ℂ => s+(t:ℂ)*I
  have zr (s : ℂ) : (Z s).re=s.re := by simp [Z]
  have zi (x v : ℝ) : (Z (PerronRamp.slope x v)).im=2*Real.pi*v+t := by simp [Z,PerronRamp.slope]
  have U₁ := sizeOne mp t
  let W := C*(growthConst*size m t)
  have Wz : 0≤W := mul_nonneg cz (mul_nonneg growthPos (zero_le_one.trans U₁))
  have h := shiftedPrefix χ t (n:=n) (by omega) (G:=G∘Z) Wz
    (fun s hs => (hol (Z s) (by rwa [zr])).comp s (differentiableAt_id.add_const _))
    (fun v => eq _ (by rw [zr,PerronRamp.slopeRe]))
    (fun x hx v => by
      have q := bd (Z (PerronRamp.slope x v)) (by rwa [zr,PerronRamp.slopeRe])
      rw [zi] at q
      exact q.trans ((mul_le_mul_of_nonneg_left (logShift mp t v) cz).trans_eq (mul_assoc _ _ _).symm))
  have n₁ : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have coeff : 0≤left+2*d := by norm_num [left,d,eta]
  have hi := Real.rpow_le_rpow (Nat.cast_nonneg (n+1)) (show ((n+1:ℕ):ℝ)≤2*(n:ℝ) by push_cast;linarith only [n₁]) coeff
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hi
  have pow := hi.trans (mul_le_mul (show (2:ℝ)^(left+2*d)≤2 by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show left+2*d≤1 by norm_num [left,d,eta])))
    (Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num [left,d,eta,tau,sigma,delta] : left+2*d≤tau))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by norm_num))
  apply h.trans ((mul_le_mul_of_nonneg_left pow (mul_nonneg kz Wz)).trans_eq ?_)
  dsimp only [W,k];ring

end MangoldtStrip
#print axioms MangoldtStrip.weak
