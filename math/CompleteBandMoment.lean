module

public import PhysicalFibreMoment
public import PhysicalParentBand

@[expose] public section

/-! Astra 6.2. An entire physical dyadic prime band, with its original
weights and forbidden primes, has bounded determinant-content energy. -/
noncomputable section
namespace CompleteBandMoment
open Finset Filter Real SmoothRatios ScalarPopulations ScalarContentBounds
open ContentProjection FixedContentBand DividedUnitContent RetainedScalarCharge
open PhysicalParentBand FibreMomentPrice
open scoped BigOperators Classical Topology

def band (P : ℕ) := PrimeCharacteristic.primes P (2*P)
def allowed (P h : ℕ) := (band P).filter (fun p => ¬p∣h)
def multiplier (P : ℕ) (ω : ℝ) := 16*log (2*P:ℕ)*(exp 5/ω)

theorem allowedEq (P h : ℕ) : allowed P h=parents P h := by
  ext p
  change (p∈(band P).filter _) ↔ p∈(band P).filter _
  simp only [mem_filter]
  constructor
  · rintro ⟨b,dv⟩;exact ⟨b,(mem_filter.mp b).2.coprime_iff_not_dvd.mpr dv⟩
  · rintro ⟨b,cp⟩;exact ⟨b,(mem_filter.mp b).2.coprime_iff_not_dvd.mp cp⟩

theorem comparable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃v : ℝ,∀ᶠ P : ℕ in atTop,∀(e x h : ℕ) (w : ℕ→ℝ) (ω : ℝ),
    64≤e → 0<x → 0<h → log h≤(P:ℝ)/8 → 0<ω →
    let J := allowed P h
    let y : ℕ := 2^e
    let Y := log y
    (∀p∈J,ω≤w p ∧ w p≤1) →
    (∀p∈J,v≤ index e x p ∧ index e x p≤Y ∧ Y≤(index e x p)^4) →
    ∀p∈J,w p*dens e x p ≤ multiplier P ω*reference J w (dens e x) := by
  obtain ⟨v,_,ratio⟩ := PhysicalParentBand.comparable rh
  refine ⟨v,?_⟩
  filter_upwards [PhysicalParentBand.charge rh grh,eventually_ge_atTop (1:ℕ)] with P cost pp
  intro e x h w ω wide xp hp small op J y Y wgt par p pj
  let C := exp 5/ω
  have cp : 0≤C := div_nonneg (exp_pos _).le op.le
  have feasible (q) (qj : q∈J) : q∈Ioc P (2*P) := (mem_filter.mp (mem_filter.mp qj).1).1
  have dz (q : ℕ) : 0≤dens e x q := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have wz (q) (qj : q∈J) := op.le.trans (wgt q qj).1
  have limits (p) (pj : p∈J) (q) (qj : q∈J) : w p*dens e x p≤C*(w q*dens e x q) := by
    have pair := ratio e P p q (x:ℝ) wide pp (feasible _ pj) (feasible _ qj) (Nat.cast_pos.mpr xp)
      (par q qj).1 (par q qj).2.1 (par q qj).2.2
    change dens e x p≤exp 5*dens e x q at pair
    have first := mul_le_of_le_one_left (dz p) (wgt p pj).2
    have second := mul_le_mul_of_nonneg_left (wgt q qj).1 cp
    have comp := mul_le_mul_of_nonneg_right second (dz q)
    have value : C*ω=exp 5 := div_mul_cancel₀ _ op.ne'
    rw [value] at comp
    exact first.trans (pair.trans (comp.trans_eq (mul_assoc _ _ _)))
  have cnt := completeBand J w (dens e x) (2*P) C cp
    (fun q qj => ⟨pp.trans (mem_Ioc.mp (feasible q qj)).1.le,(mem_Ioc.mp (feasible q qj)).2⟩)
    (fun q qj => mul_nonneg (wz q qj) (dz q)) limits pj
  have cf := cost h ω hp small op
  change 2*(P:ℝ)*C/((parents P h).card:ℝ)≤multiplier P ω at cf
  rw [←allowedEq] at cf
  have cz := referenceNonneg J w (dens e x) (fun q qj => mul_nonneg (wz q qj) (dz q))
  push_cast at cnt
  exact cnt.trans (mul_le_mul_of_nonneg_right cf cz)

theorem smaller {a b γ : ℝ} {e x len h p k : ℕ} (ab : a≤b) (s : Sizes b γ e x len h p k) :
    Sizes a γ e x len h p k := { s with large := ab.trans s.large }

theorem bounded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (A : ℝ) :
    ∃v : ℝ,∃P₀ d₀ : ℕ,∀P≥P₀,∀d≥d₀,∀(e x len h K : ℕ) (w : ℕ→ℝ) (ω γ : ℝ),
    64≤e → 0<x → 0<h → 0<K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    (K.size:ℝ)≤(d:ℝ)^4 → γ≤A/(d:ℝ) → (d:ℝ)^24≤((2^e:ℕ):ℝ) → 2^e≤P →
    0<ω → log h≤(P:ℝ)/8 → multiplier P ω≤(d:ℝ)^4 →
    (∀p∈band P,ω≤w p ∧ w p≤1) →
    (∀t∈K.divisors,∀p∈allowed P h,Sizes v γ e x len (cofactorModulus h K t) p (DividedMarkedCount.residual t p)) →
    squareMean K (mean (cell x len h) (fun n => n.gcd K)
      (ScalarPopulations.marked (2^e) (band P) w)) ≤
        256*(reference (allowed P h) w (dens e x))^2 := by
  obtain ⟨v,core⟩ := PhysicalFibreMoment.marked rh A
  obtain ⟨v',prices⟩ := comparable rh grh
  obtain ⟨P₀,allP⟩ := eventually_atTop.mp prices
  obtain ⟨d₀,allD⟩ := eventually_atTop.mp core
  refine ⟨max v v',P₀,d₀,?_⟩
  intro P pLarge d dLarge
  have price := allP P pLarge
  have moments := allD d dLarge
  intro e x len h K w ω γ wide xp hp kp hk wd gp gs bits tilt cut yP op sm peak wt par
  have m0 : 0≤multiplier P ω := mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (div_nonneg (exp_pos _).le op.le)
  have one : 1∈K.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,kp.ne'⟩
  have dom := fun p (pj : p∈allowed P h) => par 1 one p pj
  have costs := price e x h w ω wide xp hp sm op (fun p pj => wt p (mem_filter.mp pj).1)
    (fun p pj => ⟨(le_max_right _ _).trans (dom p pj).large,(dom p pj).between⟩)
  exact moments e x len h K (band P) w γ (multiplier P ω) wide xp hp kp hk wd gp gs bits tilt peak cut
    (fun p pj => ⟨(mem_filter.mp pj).2,yP.trans_lt (mem_Ioc.mp (mem_filter.mp pj).1).1,op.le.trans (wt p pj).1⟩)
    (fun t tv p pj => smaller (le_max_left _ _) (par t tv p pj)) costs m0

end CompleteBandMoment
#print axioms CompleteBandMoment.bounded
