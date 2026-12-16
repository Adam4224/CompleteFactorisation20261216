module

public import MangoldtPerron
public import ProbeExactLOTransfer

@[expose] public section

/-! Right-line inversion for the prime-power series of a number field. -/
noncomputable section
namespace BitProbePerron
open Finset Complex MeasureTheory CharacterPhases SmoothPerron SmoothEulerSeries
open IsDedekindDomain NumberField ProbeActualPrimeSums ProbeExactLOTransfer
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Q" => HeightOneSpectrum (𝓞 K) × ℕ

def power (q : Q) : ℕ := idealNorm q.1 ^ (q.2 + 1)

theorem power_pos (q : Q) : 0 < power q :=
  pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr q.1.ne_bot)) _

def coeff (s : ℂ) (q : Q) : ℂ :=
  (Real.log (idealNorm q.1) : ℂ) * (power q : ℂ)^(-s)

def sumOnRight (K : Type) [Field K] [NumberField K] (G : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s.re = 2 → HasSum (coeff (K := K) s) (G s)

private def prev (q : Q) : Q := (q.1, q.2 - 1)
private def cut (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (powerTerms n 0 (baseTerm (K := K))).image prev

private theorem mem_cut {q : Q} {n : ℕ} : q ∈ cut K n ↔ power q ≤ n := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨pos,_,le,_⟩ := mem_powerTerms.mp hp
    simpa only [power,prev,Nat.sub_add_cancel pos] using le
  · intro h
    exact mem_image.mpr ⟨(q.1,q.2+1),mem_powerTerms.mpr
      ⟨Nat.succ_pos _,power_pos q,h,trivial⟩,by simp [prev]⟩

private theorem countable_powers (K : Type) [Field K] [NumberField K] :
    Countable (HeightOneSpectrum (𝓞 K) × ℕ) := by
  apply Set.countable_univ_iff.mp
  have h : (⋃ n : ℕ, (cut K n : Set (HeightOneSpectrum (𝓞 K) × ℕ))).Countable :=
    Set.countable_iUnion (fun n => (cut K n).countable_toSet)
  exact h.mono fun q _ => Set.mem_iUnion.mpr ⟨power q,mem_cut.mpr le_rfl⟩

private theorem cut_sum (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (∑ q ∈ cut K n, Real.log (idealNorm q.1)) =
      vonMangoldtPrefix (baseTerm (K := K)) n := by
  unfold cut
  rw [sum_image]
  · rfl
  · intro p hp q hq eq
    have pp := (mem_powerTerms.mp hp).1
    have qp := (mem_powerTerms.mp hq).1
    have e : p.2 - 1 = q.2 - 1 := congrArg Prod.snd eq
    have fst := congrArg Prod.fst eq
    exact Prod.ext fst (by omega)

private def term (X : ℝ) (q : Q) (v : ℝ) :=
  coeff (PerronRamp.slope 2 v) q * kernel 2 X v

private theorem trivial_char (j : ℕ) : (1 : Character 1) (j : ZMod 1) = 1 := by
  rw [Subsingleton.elim (j : ZMod 1) 1,map_one]

private theorem term_eq (X : ℝ) (q : Q) :
    term X q = fun v => (Real.log (idealNorm q.1) : ℂ) * atom (1 : Character 1) 2 X (power q) v := by
  funext v
  dsimp only [term,coeff,atom,coefficient,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [trivial_char,one_mul,mul_assoc]

private theorem integrableTerm (X : ℝ) (q : Q) : Integrable (term X q) := by
  rw [term_eq]
  exact (atomInt (1 : Character 1) (by norm_num) le_rfl X (power_pos q)).const_mul _

private theorem integrated (X : ℝ) (q : Q) :
    (∫ v, term X q v) = (Real.log (idealNorm q.1) : ℂ) * (max (X-Real.log (power q)) 0 : ℝ) := by
  rw [term_eq,integral_const_mul,atomIntegral _ (by norm_num) le_rfl X (power_pos q),
    trivial_char,one_mul]

variable {G : ℂ → ℂ}

private theorem summedNorm (series : sumOnRight K G) (X : ℝ) :
    Summable (fun q : Q => ∫ v, ‖term X q v‖) := by
  have s := (series 2 (by norm_num)).summable
  let d := fun v => Real.exp (2*X)*‖PerronRamp.frequency 2 v‖
  apply (s.norm.mul_right (∫ v,d v)).congr
  intro q
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp only [term,coeff,norm_mul,kernel,Complex.norm_natCast_cpow_of_pos (power_pos q),
    Complex.neg_re,Complex.re_ofNat,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,PerronRamp.slopeRe,d]

theorem sharp (series : sumOnRight K G) {n : ℕ} (np : 0 < n) :
    (∫ v, G (PerronRamp.slope 2 v) *
      (kernel 2 (Real.log ((n+1:ℕ):ℝ)) v - kernel 2 (Real.log (n:ℝ)) v)) =
    (vonMangoldtPrefix (baseTerm (K := K)) n : ℂ) * (increment n : ℂ) := by
  let := countable_powers K
  let a := Real.log ((n+1:ℕ):ℝ)
  let b := Real.log (n:ℝ)
  let f := fun (q : Q) (v : ℝ) => term a q v - term b q v
  have fi (q) : Integrable (f q) := (integrableTerm a q).sub (integrableTerm b q)
  have su : Summable (fun q => ∫ v,‖f q v‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((summedNorm series a).add (summedNorm series b))
    intro q
    change _ ≤ (∫ v,‖term a q v‖) + (∫ v,‖term b q v‖)
    rw [← integral_add (integrableTerm a q).norm (integrableTerm b q).norm]
    exact integral_mono (fi q).norm ((integrableTerm a q).norm.add (integrableTerm b q).norm)
      (fun v => norm_sub_le _ _)
  have per (v) : (∑' q,f q v)=G (PerronRamp.slope 2 v)*(kernel 2 a v-kernel 2 b v) := by
    exact ((series _ (PerronRamp.slopeRe 2 v)).mul_right (kernel 2 a v-kernel 2 b v)).congr_fun
      (fun q => by dsimp [f,term];ring) |>.tsum_eq
  have exactTerm (q : Q) : (∫ v,f q v) = if q ∈ cut K n then
      (Real.log (idealNorm q.1) : ℂ)*(increment n:ℂ) else 0 := by
    dsimp only [f]
    rw [integral_sub (integrableTerm a q) (integrableTerm b q),integrated,integrated,
      ← mul_sub,← Complex.ofReal_sub]
    change _ * (↑(ramp (a-Real.log (power q))-ramp (b-Real.log (power q))) : ℂ) = _
    rw [integerRamp np (power_pos q)]
    simp only [mem_cut]
    split <;> simp
  have all := (hasSum_integral_of_summable_integral_norm fi su).tsum_eq
  simp_rw [exactTerm,per] at all
  rw [← all,tsum_eq_sum (s:=cut K n) (fun q hq => ite_eq_right hq),← cut_sum,
    Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl (fun q hq => ite_eq_left hq)

end BitProbePerron
#print axioms BitProbePerron.sharp
