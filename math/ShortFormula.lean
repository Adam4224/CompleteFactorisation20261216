module

public import SmoothShortSieve

@[expose] public section

/-! Astra 6.2. A finite version of the scalar pattern formula requiring
only moderate shifts of ordinary smooth intervals. The Euler-product and
sieve errors are uniform in the scores and in the prime unit modulus. -/
namespace ShortFormula
open Finset Real SmoothIntervals ScalarPopulations SmoothPatternCounts SmoothSieveTransfer
open SaddleFormula SaddleProducts ProgressionSieve ContentProjection SmoothShortSieve DeterminantExceptions
open scoped BigOperators Classical

noncomputable def error (h z k : ℕ) (β ε γ L : ℝ) :=
  let G := global h z γ L
  G*(2*(Real.log G)^k/(k.factorial:ℝ)+ε*G+(2+ε)*(h.size:ℝ)*(z:ℝ)^(-β))

theorem bounded (y h Q s z k : ℕ) (β ε γ L : ℝ) (hp : 0<h) (zp : 0<z) (sq : s∣Q) (qs : smooth z Q)
    (ez : 0≤ε) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) (ex : -β≤ -1+γ) :
    let E := forbidden y h Q s
    let S := E.filter (·≤z)
    rawError S (E\S) β ε k ≤ signed E β*error h z k β ε γ L := by
  intro E S
  let T := E\S
  let G := global h z γ L
  let a (p : ℕ) := (p:ℝ)^(-β)
  have bp : 0<β := by linarith only [gs,ex]
  have pr (p) (pe : p∈E) := primes y h Q s p pe
  have sub : S⊆E := filter_subset _ _
  have sn := signedPos E pr bp
  have invb : (signed E β)⁻¹≤G := by
    rw [show (signed E β)⁻¹=reciprocal E (-β) by simp only [signed,reciprocal,prod_inv_distrib]]
    exact (reciprocalMonotone E pr ex (by linarith only [gs])).trans (allFactors y h Q s z hp zp sq qs gp gs sc)
  have invS : reciprocal S (-β)≤G := (reciprocalSubset S E sub pr (neg_lt_zero.mpr bp)).trans
    (by simpa only [signed,reciprocal,prod_inv_distrib] using invb)
  have yes := (positiveToReciprocal S (fun p ps => pr p (sub ps)) (neg_lt_zero.mpr bp)).trans invS
  have gz := (inv_pos.mpr sn).trans_le invb
  have logBound : (∑ p∈S,a p)≤Real.log G := by
    have loc (p) (pp : p∈S) : a p ≤ Real.log ((1-a p)⁻¹) := by
      have pos := SmoothEuler.localPositive (pr p (sub pp)) (neg_lt_zero.mpr bp)
      rw [Real.log_inv]
      have l := Real.log_le_sub_one_of_pos pos
      change Real.log (1-a p)≤(1-a p)-1 at l
      linarith only [l]
    have isum := sum_le_sum loc
    rw [← Real.log_prod (fun p ph => inv_ne_zero (SmoothEuler.localPositive (pr p (sub ph)) (neg_lt_zero.mpr bp)).ne')] at isum
    exact isum.trans (Real.log_le_log (prod_pos fun p ph => inv_pos.mpr (SmoothEuler.localPositive (pr p (sub ph)) (neg_lt_zero.mpr bp))) invS)
  have Tsub : T⊆h.primeFactors := by
    intro p pt
    obtain ⟨pe,ns⟩ := mem_sdiff.mp pt
    have above : ¬p≤z := fun low => ns (mem_filter.mpr ⟨pe,low⟩)
    rcases mem_union.mp pe with ph|ph
    · exact (mem_filter.mp ph).1
    · have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ph
      exact (above (Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp qs p pr (dv.trans (Nat.div_dvd_of_dvd sq))))).elim
  have tail : (∑ p∈T,a p) ≤ (h.size:ℝ)*(z:ℝ)^(-β) := by
    calc
      _ ≤ ∑ _p∈T,(z:ℝ)^(-β) := by
        apply sum_le_sum; intro p ph
        have above : z≤p := (lt_of_not_ge (fun le => (mem_sdiff.mp ph).2 (mem_filter.mpr ⟨(mem_sdiff.mp ph).1,le⟩))).le
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast zp) (by exact_mod_cast above) (neg_nonpos.mpr bp.le)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right
                    (by exact_mod_cast (card_le_card Tsub).trans (TotientLoss.primeCount h hp).le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have sumz := sum_nonneg (s:=S) (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) (-β))
  have lg := sumz.trans logBound
  let R := 2*(Real.log G)^k/(k.factorial:ℝ)+ε*G+(2+ε)*(h.size:ℝ)*(z:ℝ)^(-β)
  have ep : rawError S T β ε k≤R := by
    have fact : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    have powers := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sumz logBound k) (by norm_num : (0:ℝ)≤2)) fact.le
    have prod := mul_le_mul_of_nonneg_left yes ez
    have rest := mul_le_mul_of_nonneg_left tail (show 0≤2+ε by linarith)
    dsimp only [R,rawError]; change _+(2+ε)*(∑ p∈T,a p)≤_
    linarith only [powers,prod,rest]
  have Rz : 0≤R := by dsimp only [R];positivity
  have paid : 1≤signed E β*G := by
    have m := mul_le_mul_of_nonneg_left invb sn.le
    rwa [mul_inv_cancel₀ sn.ne'] at m
  exact ep.trans (by
    change R≤signed E β*(G*R)
    rw [← mul_assoc];exact le_mul_of_one_le_left Rz paid)

theorem ratio (y x len xn ln z h s U k ν : ℕ) (ρ β ε γ L : ℝ)
    (hp : 0<h) (zp : 0<z) (lp : 0<len) (zy : z≤y) (sq : s∣modulus z h) (su : s≤U)
    (rz : 0≤ρ) (ez : 0≤ε) (gp : 0<γ) (gs : γ≤1/2) (sc : γ*Real.log (2*(z:ℝ))≤L) (ex : -β≤ -1+γ) :
    let Q := modulus z h
    let κ := (len:ℝ)*ρ*(s:ℝ)^(-β)
    let F d := ((segment y xn ln (s*d)).card:ℝ)
    let δ := UniformPattern.error z k h U len γ L
    (∀d : ℕ, 0<d → d≤max (z^ν) y → |F d-κ*(d:ℝ)^(-β)|≤κ*ε*(d:ℝ)^(-β)) →
    δ≤1/2 →
    |((numerator y xn ln h Q s).card:ℝ)/((CellPeriods.fibre x len h Q s).card:ℝ)-shape ρ β h y Q s| ≤
      2*(error h z ν β ε γ L+δ)*shape ρ β h y Q s := by
  intro Q κ F δ localInput small
  have bp : 0<β := by linarith only [gs,ex]
  have qp : 0<Q := modulusPos z h
  have sp : 0<(s:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos sq qp
  have cop : h.Coprime Q := modulusCoprime z h
  have cs := (Nat.Coprime.coprime_dvd_right sq cop).symm
  have q0 := modulusSmooth z h
  have qs : smooth y Q := Nat.mem_smoothNumbers'.mpr fun p pp dv =>
    (Nat.mem_smoothNumbers'.mp q0 p pp dv).trans_le (Nat.succ_le_succ zy)
  have kz : 0≤κ := mul_nonneg (mul_nonneg (Nat.cast_nonneg len) rz) (Real.rpow_nonneg sp.le _)
  have raw := numeratorShort y xn ln h Q s z ν κ ε β hp qp sq cs qs zp bp kz ez localInput
  have bound := bounded y h Q s z ν β ε γ L hp zp sq q0 ez gp gs sc ex
  have tot := raw.trans (mul_le_mul_of_nonneg_left bound kz)
  rw [← mul_assoc] at tot
  let E := forbidden y h Q s
  have re := signedPos E (primes y h Q s) bp
  have rawPos : 0≤rawError (E.filter (·≤z)) (E\(E.filter (·≤z))) β ε ν := by
    dsimp only [rawError,positive];positivity
  have good := nonneg_of_mul_nonneg_right (rawPos.trans bound) re
  exact scoreQuotient y x len z h s U k ρ β _ γ L _ hp lp sq su rz bp good gp gs sc tot small

end ShortFormula
#print axioms ShortFormula.bounded
#print axioms ShortFormula.ratio
