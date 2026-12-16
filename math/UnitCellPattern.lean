module

public import PhasePooling
public import ScalarPopulations

@[expose] public section

/-! Astra 6.2. The denominator of a clipped conditional smoothness
expectation on the physical cell, with a relative factorial error. -/
namespace UnitCellPattern
open Finset ContentProjection ProgressionSieve PatternArithmetic PatternFrequency PhasePooling
open DeterminantExceptions
open scoped Classical BigOperators

noncomputable def probability (Q s : ℕ) := (1/(s:ℝ))*density (Q/s).primeFactors

theorem plain (h a z s : ℕ) (hp0 : 0<h) (sq : s∣modulus z h) : phaseDensity h a (modulus z h) s=probability (modulus z h) s := by
  let Q := modulus z h
  have cop := modulusCoprime z h
  have cs : h.Coprime s := Nat.Coprime.coprime_dvd_right sq cop
  have rel : residual h s=h := by rw [PatternArithmetic.residual,cs.gcd_eq_one,Nat.div_one]
  have no (p) (hp : p∈(Q/s).primeFactors) : ¬p∣h := by
    have dvd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd sq)
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (Nat.Coprime.coprime_dvd_right dvd cop).symm
  have ok : compatible h a Q s := by
    refine ⟨cs.gcd_eq_one ▸ one_dvd a,fun p hp dv => ?_⟩
    exact (no p hp (rel ▸ dv)).elim
  have eq : free h Q s=(Q/s).primeFactors := filter_true_of_mem (fun p hp => by rw [rel];exact no p hp)
  change (if compatible h a Q s then _ else _) = _
  rw [if_pos ok,cs.lcm_eq_mul,eq,probability,Nat.cast_mul]
  have hp : (h:ℝ)≠0 := by exact_mod_cast hp0.ne'
  have sp : (s:ℝ)≠0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos sq (modulusPos z h)).ne'
  field_simp [hp,sp]
  rfl

theorem rawDenominator (x len h z s U k : ℕ) (hp : 0<h) (lp : 0<len)
    (sq : s∣modulus z h) (su : s≤U)
    {τ L : ℝ} (tp : 0<τ) (ts : τ≤1/2) (sc : τ*Real.log (2*(z:ℝ))≤L) :
    let Q := modulus z h
    let cnt := ((cell x len h).filter (fun n => n.gcd Q=s)).card
    let M := ((h.totient:ℝ)*(len:ℝ)/h)*probability Q s
    |(cnt:ℝ)-M|≤M*UniformPattern.error z k h U len τ L := by
  intro Q cnt M
  let eps := UniformPattern.error z k h U len τ L
  let R := (len:ℝ)/h*probability Q s
  let base := phases h 1
  have card : base.card=h.totient := by
    have eq : base=(range h).filter (fun n => h.Coprime n) := by
      ext n
      simp only [base,phases,mem_filter]
      rw [Nat.coprime_comm]
    rw [eq]; exact (Nat.totient_eq_card_coprime h).symm
  have per (a) (_ha : a∈base) : |((withContent (x+1) len h a Q s).card:ℝ)-R|≤R*eps := by
    have b := UniformPattern.full (x+1) len h a z h s U k hp lp sq su tp ts sc
    change |((withContent (x+1) len h a Q s).card:ℝ)-(len:ℝ)/h*phaseDensity h a Q s| ≤
      ((len:ℝ)/h*phaseDensity h a Q s)*eps at b
    rwa [plain h a z s hp sq] at b
  have cellEq : pool (x+1) len h 1=cell x len h := by
    rw [CellPeriods.cellIoc]
    ext n
    simp only [pool,mem_filter]
    rw [Nat.coprime_comm]
  have eq := byPhase (x+1) len h 1 hp (fun n => if n.gcd Q=s then (1:ℝ) else 0)
  simp only [ContentProjection.sumInd,one_mul,cellEq] at eq
  change (∑ a∈base,((withContent (x+1) len h a Q s).card:ℝ))=(cnt:ℝ) at eq
  have scale : (base.card:ℝ)*R=M := by rw [card]; dsimp only [R,M]; ring
  have sum : (∑ a∈base,(((withContent (x+1) len h a Q s).card:ℝ)-R))=(cnt:ℝ)-M := by
    rw [sum_sub_distrib,eq,sum_const,nsmul_eq_mul,scale]
  rw [← sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc,scale]

end UnitCellPattern
#print axioms UnitCellPattern.rawDenominator
