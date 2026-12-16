module

public import PhysicalContentWindow

@[expose] public section

/-! Astra 6.2. The positive point tests on the actual retained integer
cell, from ordinary RH and explicit size inequalities alone. -/
noncomputable section
namespace RetainedScalarCharge
open Finset Filter Real SmoothRatios ScalarPopulations SmoothIntervals
open TiltedPrimeBand TiltedLimits PhysicalSmoothProjection ContentProjection
open CellPeriods DividedUnitContent DividedMarkedCount FixedContentBand
open scoped BigOperators Classical Topology

structure Sizes (v γ : ℝ) (e x len h p a : ℕ) : Prop where
  large : v≤ index e x p
  between : let u := index e x p; let Y := log (((2^e:ℕ):ℝ)); u≤Y ∧ Y≤u^4
  length : let u := index e x p; exp (-(eta u))≤(len:ℝ)/x ∧ (len:ℝ)/x≤1/u
  bits : (h.size:ℝ)≤(index e x p)^4
  shift : log (a:ℝ)≤log (((2^e:ℕ):ℝ))*(L (index e x p))^4
  exponent : 32*L (index e x p)≤γ*log (((2^e:ℕ):ℝ))

theorem cutoffs : ∀ᶠ u : ℝ in atTop,∃z b : ℕ,u^10≤(z:ℝ) ∧ (z:ℝ)≤u^20 ∧
    (L u)^2≤(b:ℝ) ∧ (b:ℝ)≤100*(L u)^2 := by
  filter_upwards [eventually_ge_atTop (8:ℝ),TiltedPhysicalBand.parameters] with u u8 fr
  refine ⟨⌈u^12⌉₊,⌈(L u)^2⌉₊,?_,?_,Nat.le_ceil _,?_⟩
  · exact (pow_le_pow_right₀ (by linarith only [u8] : 1≤u) (by decide : 10≤12)).trans (Nat.le_ceil _)
  · have first := Nat.ceil_lt_add_one (by positivity : 0≤u^12)
    have h : 2≤u^8 := (by linarith only [u8] : (2:ℝ)≤u).trans
      (le_self_pow₀ (by linarith only [u8] : 1≤u) (by decide : 8≠0))
    have one : 1≤u^12 := one_le_pow₀ (n := _) (by linarith only [u8])
    have bigger := mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith only [u8] : 0≤u) 12)
    nlinarith only [first.le,one,bigger]
  · have first := Nat.ceil_lt_add_one (sq_nonneg (L u))
    have one := one_le_pow₀ (n := 2) fr.2.1
    linarith only [first,one]

theorem build (u₀ : ℝ) : ∃v : ℝ,∀(e x len h p a : ℕ) (γ : ℝ),64≤e → 0<a →
    Sizes v γ e x len h p a → (h.size:ℝ)/((2^e:ℕ):ℝ)≤1/2 ∧ Window u₀ γ e x len h p a := by
  obtain ⟨v,hv⟩ := eventually_atTop.mp ((PhysicalContentWindow.calibrate u₀).and cutoffs)
  refine ⟨v,?_⟩
  intro e x len h p a γ wide ap par
  obtain ⟨good,z,b,zl,zh,bl,bh⟩ := hv _ par.large
  exact good e x len h p a z b γ wide ap rfl par.between.1 par.between.2 par.length.1 par.length.2
    zl zh par.bits bl bh par.shift par.exponent

theorem ordinary (rh : RiemannHypothesis) : ∃v : ℝ,∀(e x len h K t : ℕ) (γ : ℝ),64≤e →
    0<x → 0<h → 0<K → t∣K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    Sizes v γ e x len (cofactorModulus h K t) 1 t →
    mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.ordinary (2^e)) t ≤
       8*(dens e x 1)*(t:ℝ)^γ := by
  obtain ⟨u₀,source⟩ := arithmetic rh
  obtain ⟨v,witness⟩ := build u₀
  refine ⟨v,?_⟩
  intro e x len h K t γ wide xp hp kp ht hk wd gp gs par
  have tp := Nat.pos_of_dvd_of_pos ht kp
  obtain ⟨size,win⟩ := witness _ _ _ _ _ _ _ wide tp par
  have raw := source e x len h K t 1 t γ wide xp hp kp ht hk wd (by decide) tp gp gs size win
  simp only [Nat.cast_one,div_one] at raw
  have card := FixedContentCharge.ordinaryCard x len h K t (2^e) kp ht hk
  have lhs := (div_le_div_of_nonneg_right (Nat.cast_le.mpr card) (Nat.cast_nonneg (fibre x len h K t).card)).trans raw
  have tilt := tiltPower t t tp le_rfl win.belowOne win.tilt
  have dz : 0≤dens e x 1 := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have cmp := mul_le_mul_of_nonneg_left tilt (show 0≤8*dens e x 1 by positivity)
  change (∑n∈fibre x len h K t,ScalarPopulations.ordinary (2^e) n)/_≤_
  simp only [ScalarPopulations.ordinary,sum_boole]
  exact lhs.trans ((le_of_eq (by ring)).trans cmp)

/-- Primes dividing the fixed unit modulus vanish identically on this fibre. -/
theorem unitBand (x len h K t y : ℕ) (J : Finset ℕ) (w : ℕ→ℝ) (prime : ∀p∈J,p.Prime) :
    mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.marked y J w) t =
    mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.marked y (J.filter (fun p => ¬p∣h)) w) t := by
  rw [sumFiltered,sumFiltered,sum_filter]
  apply sum_congr rfl
  intro p pj
  split
  next => rfl
  next hp =>
    have dh : p∣h := by simpa using hp
    have empty : (fibre x len h K t).filter (hit y p)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨nf,hpn⟩ := mem_filter.mp hn
      have unit : n.Coprime h := (mem_filter.mp (mem_filter.mp nf).1).2
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime p pj,hpn.1,dh⟩) unit
    simp [empty]

theorem band (rh : RiemannHypothesis) : ∃v : ℝ,∀(e x len h K t : ℕ) (J : Finset ℕ) (w : ℕ→ℝ)
    (γ M : ℝ),64≤e → 0<x → 0<h → 0<K → t∣K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    let m := cofactorModulus h K t
    let J₀ := J.filter (fun p => ¬p∣h)
    let c := ∑p∈J₀,w p*dens e x p/(p:ℝ)
    (∀p∈J,p.Prime ∧ 2^e<p ∧ 0≤w p) →
    (∀p∈J₀,Sizes v γ e x len m p (DividedMarkedCount.residual t p)) →
    (∀p∈J₀,w p*dens e x p≤M*c) → 0≤M →
    mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.marked (2^e) J w) t ≤
        8*(t:ℝ)^γ*c*(1+if ∃p∈J₀,p∣t then M else 0) := by
  obtain ⟨u₀,source⟩ := FixedContentBand.actual rh
  obtain ⟨v,witness⟩ := build u₀
  refine ⟨v,?_⟩
  intro e x len h K t J w γ M wide xp hp kp ht hk wd gp gs m J₀ c primes par comp mz
  rw [unitBand _ _ _ _ _ _ _ _ (fun p pj => (primes p pj).1)]
  have tp := Nat.pos_of_dvd_of_pos ht kp
  have params (p : ℕ) (pj : p∈J₀) := by
    have pp := (primes p (mem_filter.mp pj).1).1.pos
    have ap : 0<DividedMarkedCount.residual t p := by
      dsimp only [DividedMarkedCount.residual];split
      next pt => exact Nat.div_pos (Nat.le_of_dvd tp pt) pp
      next => exact tp
    exact witness _ _ _ _ _ _ _ wide ap (par p pj)
  by_cases ne : J₀.Nonempty
  · obtain ⟨p,pj⟩ := ne
    exact source e x len h K t J₀ w γ M wide xp hp kp ht hk wd gp gs (params p pj).1
      (fun p pj => ⟨(primes p (mem_filter.mp pj).1).1,(primes p (mem_filter.mp pj).1).2.1,
        (primes p (mem_filter.mp pj).1).2.2,(params p pj).2⟩) comp mz
  · have empty : J₀=∅ := not_nonempty_iff_eq_empty.mp ne
    change mean _ _ (ScalarPopulations.marked _ J₀ w) _≤_
    rw [sumFiltered];simp [c,empty]

end RetainedScalarCharge
#print axioms RetainedScalarCharge.ordinary
#print axioms RetainedScalarCharge.band
