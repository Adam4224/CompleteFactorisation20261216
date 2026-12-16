module

public import LocalZeroStrip
public import PoleCutoff
public import PrimeLogTransform

@[expose] public section

/-! Astra 6.2. The pole-cleared logarithmic derivative supplies the
weaker ordinary-RH prime estimate needed at both recognition scales. -/
noncomputable section
namespace PrincipalStrip
open Complex (I)
open Set MeasureTheory CharacterPhases PrimePowerRemoval PrimeLogTransform
open SmoothPerron PerronKernel SmoothPrefixTransfer MangoldtPerron MangoldtStrip EulerCutoff
open scoped Classical

def Source (C : ℝ) : Prop := ∃G : ℂ→ℂ,(∀s:ℂ,s.re∈Icc left 2 → DifferentiableAt ℂ G s) ∧
  (∀s:ℂ,s.re=2 → G s=logDer (1:Character 1) s-1/(s-1)) ∧
  (∀s:ℂ,s.re∈Icc left 2 → ‖G s‖≤C*Real.log (2+|s.im|))

theorem integralRight {G : ℝ→ℂ} {a b W : ℝ} (cont : Continuous G) (ba : b<a) (wz : 0≤W)
    (bd : ∀v,‖G v‖≤W*(weight v)^d) : Integrable (fun v => G v*(kernel 2 a v-kernel 2 b v)) := by
  let C := W*((4*(8:ℝ)^(2*d))*(Real.exp (2*a)*(a-b)*(a-b)^(-(2*d))))
  have hc := cont.mul ((PerronPole.kernelCont a).sub (PerronPole.kernelCont b))
  apply ((densityIntegrable dpos).const_mul C).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro v
  change ‖G v * (kernel 2 a v - kernel 2 b v)‖ ≤ C * density d v
  rw [norm_mul]
  apply (mul_le_mul (bd v) (envelope (by norm_num : (1:ℝ)/2≤2) ba dpos (by norm_num [d,eta]) v)
    (norm_nonneg _) (mul_nonneg wz (Real.rpow_nonneg (weightPos v).le _))).trans_eq
  dsimp only [C,density];rw [show -1-d=d+(-1-2*d) by ring,Real.rpow_add (weightPos v)];ring

theorem weak {C : ℝ} (cz : 0≤C) (src : Source C) (ξ : ℝ) {n : ℕ} (np : 0<n) :
    ‖partialSum (mangoldt ξ) n-main ξ n‖≤
      ((4*8^(2*d))*(2/d))*(C*(growthConst*size 1 (-ξ)))*((n+1:ℕ):ℝ)^(left+2*d)+3 := by
  obtain ⟨G,hol,agree,bd⟩ := src
  let Z := fun s : ℂ => s+((-ξ:ℝ):ℂ)*I
  let F := fun s => G (Z s)
  let c : ℂ := 1+PrimeLogTransform.slope ξ
  let a := Real.log ((n+1:ℕ):ℝ)
  let b := Real.log (n:ℝ)
  let h := a-b
  let χ : Character 1 := 1
  let M := EulerPrimeShells.mangoldtPrefix χ (-ξ) n
  let J := ∫v,PerronPole.edge c a v-PerronPole.edge c b v
  let W := C*(growthConst*size 1 (-ξ))
  have wz : 0≤W := mul_nonneg cz (mul_nonneg growthPos (zero_le_one.trans (sizeOne Nat.zero_lt_one _)))
  have a₀ : 0≤a := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hpos : 0<h := (one_div_pos.mpr (show 0<((n+1:ℕ):ℝ) by positivity)).trans_le (incLower np)
  have hc : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have cr : c.re=1 := by simp [c,PrimeLogTransform.slope]
  have zr (s : ℂ) : (Z s).re=s.re := by simp [Z]
  have zi (x v : ℝ) : (Z (PerronRamp.slope x v)).im=2*Real.pi*v+(-ξ) := by simp [Z,PerronRamp.slope]
  have reg (s : ℂ) (hs : s.re∈Icc left 2) : DifferentiableAt ℂ F s :=
    (hol (Z s) (by rwa [zr])).comp s (differentiableAt_id.add_const _)
  have growth (x) (hx : x∈Icc left 2) (v) : ‖F (PerronRamp.slope x v)‖≤W*(weight v)^d := by
    have q := bd (Z (PerronRamp.slope x v)) (by rwa [zr,PerronRamp.slopeRe])
    rw [zi] at q
    have g := logShift (m:=1) Nat.zero_lt_one (-ξ) v
    simp only [Nat.cast_one,one_mul] at g
    exact q.trans ((mul_le_mul_of_nonneg_left g cz).trans_eq (mul_assoc _ _ _).symm)
  have so : left≤2 := by norm_num [left,d,eta]
  have half : 1/2≤left := by norm_num [left,d,eta]
  have two : 2*d≤1 := by norm_num [d,eta]
  have right (v) : F (PerronRamp.slope 2 v)=logDer χ (point (-ξ) v)-1/(PerronRamp.slope 2 v-c) := by
    have eq := agree (Z (PerronRamp.slope 2 v)) (by rw [zr,PerronRamp.slopeRe])
    change G (Z (PerronRamp.slope 2 v))=_
    rw [eq];congr 2;dsimp [Z,c,PrimeLogTransform.slope];push_cast;ring
  let H := fun x v => F (PerronRamp.slope x v)*(kernel x a v-kernel x b v)
  have int : Integrable (H 2) := by
    apply integralRight _ (sub_pos.mp hpos) wz (growth 2 ⟨so,le_rfl⟩)
    apply continuous_iff_continuousAt.mpr;intro v
    have sc : Continuous (PerronRamp.slope 2) := by unfold PerronRamp.slope;fun_prop
    exact (reg _ (by rw [PerronRamp.slopeRe];exact ⟨so,le_rfl⟩)).continuousAt.comp sc.continuousAt
  have D : Integrable (fun v => PerronPole.edge c a v-PerronPole.edge c b v) := (PerronPole.poleIntegrable cr a).sub (PerronPole.poleIntegrable cr b)
  have sum : (∫v,H 2 v)+J=M*(h:ℂ) := by
    rw [show J=∫v,PerronPole.edge c a v-PerronPole.edge c b v from rfl,←integral_add int D]
    have ideal := MangoldtPerron.sharp χ (-ξ) np
    refine (integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))).trans ideal
    dsimp only [H];rw [right];dsimp only [PerronPole.edge];ring
  have cross := PerronStrip.move F half so dpos two wz a₀ (sub_pos.mp hpos) reg growth
  have S : (∫v,H left v)=(M-J/(h:ℂ))*(h:ℂ) := by
    change (∫v,H 2 v)=(∫v,H left v) at cross
    rw [←cross,sub_mul,div_mul_cancel₀ _ hc];exact eq_sub_of_add_eq sum
  have cap := integralEstimate _ _ np half dpos two wz (growth left ⟨le_rfl,so⟩) S
  have mval : M=partialSum (mangoldt ξ) n := by
    dsimp only [M,EulerPrimeShells.mangoldtPrefix,partialSum]
    apply Finset.sum_congr rfl;intro j _
    have one : χ (j:ZMod 1)=1 := by rw [Subsingleton.elim (j:ZMod 1) 1,map_one]
    change χ _*mangoldt (-(-ξ)) j=_
    rw [one,one_mul,neg_neg]
  have mainEq : Complex.exp (c*(b:ℂ))/c=main ξ n := by
    have nx : 0<(n:ℝ) := Nat.cast_pos.mpr np
    dsimp only [main,c,phase,RoundedPrimePhases.wave,b]
    rw [add_mul,one_mul,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log nx]
    push_cast;unfold PrimeLogTransform.slope;congr 3;ring
  have pole := PoleCutoff.error cr np
  change ‖J-(Complex.exp (c*(b:ℂ))/c)*(h:ℂ)‖≤3*h at pole
  rw [mainEq] at pole
  have err : ‖J/(h:ℂ)-main ξ n‖≤3 := by
    rw [show J/(h:ℂ)-main ξ n=(J-main ξ n*(h:ℂ))/(h:ℂ) by field_simp <;> ring,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_le_iff₀ hpos]
    exact pole
  rw [←mval]
  exact (norm_sub_le_norm_sub_add_norm_sub M (J/(h:ℂ)) (main ξ n)).trans (add_le_add cap err)

end PrincipalStrip
#print axioms PrincipalStrip.weak
