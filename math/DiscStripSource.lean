module

public import DiscLogBound
public import RecognitionFromStrip
public import SmoothFromStrip

@[expose] public section

/-! Astra 6.2. A direct fixed-strip source from logarithms of the
pole-cleared continuation on zero-free discs and its polynomial growth. -/
noncomputable section
namespace DiscStripSource
open Metric Set CharacterPhases EulerCutoff MangoldtStrip SmoothPrefixTransfer MangoldtPerron

def centre (t : ℝ) : ℂ := ⟨2,t⟩
def radius : ℝ := 3/2-d/2
def cap (m : ℕ) (t : ℝ) : ℝ := 160*(m:ℝ)*(2+|t|)^2
def scale : ℝ := 480/d^2
def negativeLogDer (F : ℂ→ℂ) (z : ℂ) := -(deriv F z/F z)

def Discs (m : ℕ) (F : ℂ→ℂ) : Prop := ∀t : ℝ,
  ∃g : ℂ→ℂ,DifferentiableOn ℂ g (ball (centre t) radius) ∧ g (centre t)=0 ∧ F (centre t)≠0 ∧
    (∀s∈ball (centre t) radius,F s=Complex.exp (g s)*F (centre t)) ∧
    (∀s∈ball (centre t) radius,‖F s‖<cap m t*‖F (centre t)‖)

theorem capLog {m : ℕ} (mp : 0<m) (t : ℝ) :
    1<cap m t ∧ Real.log (cap m t)≤10*Real.log ((m:ℝ)*(2+|t|)) := by
  let T := 2+|t|
  let X := (m:ℝ)*T
  have m₁ : 1≤(m:ℝ) := by exact_mod_cast mp
  have t₂ : 2≤T := by dsimp [T];linarith only [_root_.abs_nonneg t]
  have tp : 0≤T := by linarith
  have tx : T≤X := le_mul_of_one_le_left tp m₁
  have x₂ := t₂.trans tx
  have p : 1<cap m t := by
    change 1<160*(m:ℝ)*T^2
    have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) t₂ 2
    nlinarith [mul_nonneg (sub_nonneg.mpr m₁) (sq_nonneg T)]
  refine ⟨p,?_⟩
  have big : (160:ℝ)≤X^8 := (by norm_num : (160:ℝ)≤2^8).trans (pow_le_pow_left₀ (by norm_num) x₂ _)
  have xz := tp.trans tx
  have hi : cap m t≤X^10 := by
    calc
      cap m t = 160*X*T := by dsimp [cap,X,T];ring
      _ ≤ X^8*X*X := mul_le_mul (mul_le_mul_of_nonneg_right big xz) tx tp (by positivity)
      _ = _ := by ring
  have logB := Real.log_le_log (zero_lt_one.trans p) hi
  rwa [Real.log_pow,Nat.cast_ofNat] at logB

theorem bounds {m : ℕ} {F : ℂ→ℂ} (mp : 0<m) (data : Discs m F)
    (s : ℂ) (hs : s.re∈Icc left 2) :
    DifferentiableAt ℂ (negativeLogDer F) s ∧
      ‖negativeLogDer F s‖≤scale*Real.log ((m:ℝ)*(2+|s.im|)) := by
  let a := centre s.im
  have sub : s-a=((s.re-2:ℝ):ℂ) := by apply Complex.ext <;> simp [a,centre]
  have dz : dist s a≤3/2-d := by
    rw [dist_eq_norm,sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2)]
    have lower := hs.1
    dsimp only [left] at lower
    linarith only [lower]
  have zz : s∈ball a radius := by change dist s a<3/2-d/2;linarith only [dz,dpos]
  obtain ⟨g,reg,base,fa,eq,size⟩ := data s.im
  have ff : DifferentiableOn ℂ F (ball a radius) := (reg.cexp.mul (differentiableOn_const _)).congr eq
  have neigh := isOpen_ball.mem_nhds zz
  have f₁ : DifferentiableAt ℂ (fderiv ℂ F) s :=
    (((ff.analyticAt neigh).contDiffAt (n:=⊤)).fderiv_right (m:=1) le_top).differentiableAt one_ne_zero
  have f₂ : DifferentiableAt ℂ (deriv F) s := f₁.clm_apply (differentiableAt_const (1:ℂ))
  have nz : F s≠0 := by rw [eq s zz];exact mul_ne_zero (Complex.exp_ne_zero _) fa
  refine ⟨(f₂.div (ff.differentiableAt neigh) nz).neg,?_⟩
  obtain ⟨kp,cl⟩ := capLog mp s.im
  have estimate := DiscLogBound.logDerivative kp dpos dz reg base fa eq size
  rw [negativeLogDer,norm_neg]
  apply estimate.trans
  calc
    _ ≤ 48*(10*Real.log ((m:ℝ)*(2+|s.im|)))/d^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cl (by norm_num)) (sq_nonneg _)
    _ = _ := by dsimp [scale];ring

theorem characters (data : ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ →
    ∃F : ℂ→ℂ,Discs m F ∧ ∀s : ℂ,s.re=2 → negativeLogDer F s=logDer χ s) :
    MangoldtStrip.Source scale := by
  intro m mp χ non pr
  obtain ⟨F,discs,right⟩ := data m mp χ non pr
  exact ⟨negativeLogDer F,fun s h => (bounds mp discs s h).1,right,fun s h => (bounds mp discs s h).2⟩

theorem principal {F : ℂ→ℂ} (data : Discs 1 F) (right : ∀s:ℂ,s.re=2 →
    negativeLogDer F s=logDer (1:Character 1) s-1/(s-1)) : PrincipalStrip.Source scale := by
  refine ⟨negativeLogDer F,fun s h => (bounds Nat.zero_lt_one data s h).1,right,?_⟩
  intro s h
  simpa only [Nat.cast_one,one_mul] using (bounds Nat.zero_lt_one data s h).2

theorem scaleNonneg : 0≤scale := by dsimp [scale];positivity

theorem sharp (data : ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ →
    ∃F : ℂ→ℂ,Discs m F ∧ ∀s : ℂ,s.re=2 → negativeLogDer F s=logDer χ s) :
    ∃C : ℝ,0≤C ∧ ∀y : ℕ,SmoothPhaseBounds.PrefixBound y (1/2+loss) loss C :=
  SmoothFromStrip.sharp scaleNonneg (characters data)

abbrev allCentres {F : ℂ→ℂ} (data : Discs 1 F) (right : ∀s:ℂ,s.re=2 →
    negativeLogDer F s=logDer (1:Character 1) s-1/(s-1)) :=
  RecognitionFromStrip.allCentres scaleNonneg (principal data right)

abbrev hasseCentres {F : ℂ→ℂ} (data : Discs 1 F) (right : ∀s:ℂ,s.re=2 →
    negativeLogDer F s=logDer (1:Character 1) s-1/(s-1)) :=
  RecognitionFromStrip.hasseCentres scaleNonneg (principal data right)

end DiscStripSource
#print axioms DiscStripSource.characters
#print axioms DiscStripSource.principal
#print axioms DiscStripSource.sharp
#print axioms DiscStripSource.allCentres
#print axioms DiscStripSource.hasseCentres
