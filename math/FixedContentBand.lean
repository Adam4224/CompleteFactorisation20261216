module

public import FixedContentCharge
public import ScalarContentBounds

@[expose] public section

/-! Astra 6.2. The ordinary and complete marked tests on the actual
conditioned interval. A forced band prime contributes at most once,
even when several different primes divide the determinant content. -/
noncomputable section
namespace FixedContentBand
open Finset Filter Real SmoothRatios ScalarPopulations SmoothIntervals
open TiltedPrimeBand TiltedLimits PhysicalSmoothProjection ContentProjection
open CellPeriods DividedUnitContent DividedMarkedCount
open scoped BigOperators Classical Topology

def dens (e x p : ℕ) := density (2^e) ((x:ℝ)/p)
def beta (e x p : ℕ) := saddle e (log ((x:ℝ)/p))
def index (e x p : ℕ) := log ((x:ℝ)/p)/log (((2^e:ℕ):ℝ))

structure Window (u₀ γ : ℝ) (e x len h p a : ℕ) : Prop where
  calibrated : u₀≤ index e x p
  lower : index e x p ≤ log (((2^e:ℕ):ℝ))
  upper : log (((2^e:ℕ):ℝ)) ≤ (index e x p)^4
  lengthLow : exp (-(eta (index e x p)))≤(len:ℝ)/x
  lengthHigh : (len:ℝ)/x≤1/(index e x p)
  tilt : 1-beta e x p≤γ
  belowOne : beta e x p≤1
  sieve : ∃z b : ℕ,∃τ A : ℝ,0<z ∧ 0<τ ∧ τ≤1/2 ∧ 1-beta e x p≤τ ∧ τ*log (2*(z:ℝ))≤A ∧
    log ((a*max (z^b) (2^e):ℕ):ℝ)≤log (((2^e:ℕ):ℝ))*(L (index e x p))^5 ∧
    ShortFormula.error h z b (beta e x p) (PhysicalSmoothWindow.precision (index e x p)) τ A≤1

theorem arithmetic (rh : RiemannHypothesis) :
    ∃u₀ : ℝ,∀(e x len h K t p a : ℕ) (γ : ℝ),64≤e → 0<x → 0<h → 0<K →
    t∣K → h.Coprime K → 2*(h*K)≤len → 0<p → 0<a → 0<γ → γ≤1/2 →
    let m := cofactorModulus h K t
    (m.size:ℝ)/((2^e:ℕ):ℝ)≤1/2 → Window u₀ γ e x len m p a →
    ((DividedUnitSieve.count (2^e) x len p a m:ℝ)/(fibre x len h K t).card)≤
      8*(t:ℝ)*((dens e x p/p)*(a:ℝ)^(-beta e x p)) := by
  obtain ⟨u₀,good⟩ := eventually_atTop.mp (FixedContentCharge.charged rh)
  refine ⟨u₀,?_⟩
  intro e x len h K t p a γ wide xp hp kp ht hk w pp ap _ _ m size par
  obtain ⟨z,b,τ,A,zp,tp,ts,tilt,sc,cut,tiny⟩ := par.sieve
  have yp : 0<log (((2^e:ℕ):ℝ)) := log_pos (by exact_mod_cast
    (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : e≠0)))
  exact good (index e x p) par.calibrated e x len h K t p a z b τ A wide xp hp kp ht hk w pp ap zp tp ts sc
    (div_mul_cancel₀ _ yp.ne') par.lower par.upper par.lengthLow par.lengthHigh cut
    (by change -beta e x p≤ -1+τ;linarith only [tilt]) par.belowOne size tiny

theorem tiltPower (a t : ℕ) (ap : 0<a) (at' : a≤t) {β γ : ℝ} (bo : β≤1) (bg : 1-β≤γ) :
    (a:ℝ)*(a:ℝ)^(-β)≤(t:ℝ)^γ := by
  have ar : 0<(a:ℝ) := Nat.cast_pos.mpr ap
  calc (a:ℝ)*(a:ℝ)^(-β)=(a:ℝ)^(1-β) := by rw [sub_eq_add_neg,Real.rpow_add ar,Real.rpow_one]
       _≤(t:ℝ)^(1-β) := Real.rpow_le_rpow ar.le (Nat.cast_le.mpr at') (sub_nonneg.mpr bo)
       _≤(t:ℝ)^γ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤t by omega)) bg

theorem absentForced (x len h K t y p : ℕ) (pp : 0<p) (pt : p∣t) (bad : ¬hit y p t) :
    (fibre x len h K t).filter (hit y p)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨nf,yes⟩ := mem_filter.mp hn
  have dt : t∣n := (mem_filter.mp nf).2 ▸ Nat.gcd_dvd_left n K
  obtain ⟨j,nj⟩ := dt
  obtain ⟨a,ta⟩ := pt
  have sm : smooth y (t/p) := by
    apply Nat.mem_smoothNumbers_of_dvd yes.2
    rw [nj,ta,Nat.mul_div_cancel_left _ pp,Nat.mul_assoc,Nat.mul_div_cancel_left _ pp]
    exact dvd_mul_right _ _
  exact bad ⟨⟨a,ta⟩,sm⟩

theorem sumFiltered (x len h K t y : ℕ) (J : Finset ℕ) (w : ℕ→ℝ) :
    mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.marked y J w) t =
      ∑p∈J,w p*(((fibre x len h K t).filter (hit y p)).card:ℝ)/(fibre x len h K t).card := by
  change (∑n∈fibre x len h K t,ScalarPopulations.marked y J w n)/_ = _
  simp only [ScalarPopulations.marked,sum_comm (s:=fibre x len h K t) (t:=J),sum_div]
  apply sum_congr rfl
  intro p _
  rw [←sum_div,←sum_filter]
  simp [mul_comm,CellPeriods.fibre]

theorem actual (rh : RiemannHypothesis) :
    ∃u₀ : ℝ,∀(e x len h K t : ℕ) (J : Finset ℕ) (w : ℕ→ℝ) (γ M : ℝ),
    64≤e → 0<x → 0<h → 0<K → t∣K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    let m := cofactorModulus h K t
    let c := ∑p∈J,w p*(dens e x p)/(p:ℝ)
    (m.size:ℝ)/((2^e:ℕ):ℝ)≤1/2 →
    (∀p∈J,p.Prime ∧ 2^e<p ∧ 0≤w p ∧ Window u₀ γ e x len m p (DividedMarkedCount.residual t p)) →
    (∀p∈J,w p*dens e x p≤M*c) → 0≤M →
    mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.marked (2^e) J w) t ≤
        8*(t:ℝ)^γ*c*(1+if ∃p∈J,p∣t then M else 0) := by
  obtain ⟨u₀,source⟩ := arithmetic rh
  refine ⟨u₀,?_⟩
  intro e x len h K t J w γ M wide xp hp kp ht hk wd gp gs m c size par comp mz
  let F := (fibre x len h K t).card
  let f (p : ℕ) := ((fibre x len h K t).filter (hit (2^e) p)).card
  let T := (t:ℝ)^γ
  have tp := Nat.pos_of_dvd_of_pos ht kp
  have dz (p : ℕ) : 0≤dens e x p :=
    div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have cz : 0≤c := sum_nonneg (fun p jp => div_nonneg (mul_nonneg (par p jp).2.2.1 (dz p)) (Nat.cast_nonneg _))
  have per (p : ℕ) (jp : p∈J) :
      w p*(f p:ℝ)/F ≤ (8*T)*(w p*dens e x p/p) + (if hit (2^e) p t then (8*T)*(M*c) else 0) := by
    obtain ⟨pr,_,wz,win⟩ := par p jp
    have pp := pr.pos
    have prr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
    let a := DividedMarkedCount.residual t p
    have ap : 0<a := by
      dsimp only [a,DividedMarkedCount.residual];split
      next dv => exact Nat.div_pos (Nat.le_of_dvd tp dv) pp
      next => exact tp
    have bound := (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (parent x len h K t p (2^e) kp ht hk pr)) (Nat.cast_nonneg F)).trans
      (source e x len h K t p a γ wide xp hp kp ht hk wd pp ap gp gs size win)
    change (f p:ℝ)/F≤8*(t:ℝ)*(dens e x p/p*(a:ℝ)^(-beta e x p)) at bound
    have weighted := mul_le_mul_of_nonneg_left bound wz
    rw [←mul_div_assoc] at weighted
    have dpz := dz p
    have base : 0≤8*T*(w p*dens e x p/p) := by positivity
    by_cases pt : p∣t
    · by_cases hs : hit (2^e) p t
      · rw [if_pos hs]
        have factor : p*a=t := by dsimp only [a,DividedMarkedCount.residual];rw [if_pos pt,Nat.mul_div_cancel' pt]
        have af : a≤t := Nat.le_of_dvd tp ⟨p,by rw [←factor,Nat.mul_comm]⟩
        have tilt := tiltPower a t ap af win.belowOne win.tilt
        have eq : w p*(8*(t:ℝ)*(dens e x p/p*(a:ℝ)^(-beta e x p))) =
            8*(w p*dens e x p)*((a:ℝ)*(a:ℝ)^(-beta e x p)) := by
          rw [←factor,Nat.cast_mul];field_simp [prr.ne'] <;> ring
        rw [eq] at weighted
        have first := mul_le_mul_of_nonneg_left tilt (show 0≤8*(w p*dens e x p) by positivity)
        have cap := mul_le_mul_of_nonneg_right (comp p jp) (show 0≤8*T by positivity)
        nlinarith only [weighted,first,cap,base]
      · rw [if_neg hs,add_zero]
        have empty := absentForced x len h K t (2^e) p pp pt hs
        simpa only [f,empty,card_empty,Nat.cast_zero,mul_zero,zero_div] using base
    · have at' : a=t := if_neg pt
      have hs : ¬hit (2^e) p t := fun q => pt q.1
      rw [if_neg hs,add_zero]
      rw [at'] at weighted
      have tilt := tiltPower t t tp le_rfl win.belowOne win.tilt
      have bound' := mul_le_mul_of_nonneg_left tilt (show 0≤8*(w p*dens e x p/p) by positivity)
      dsimp only [T]
      calc _≤_ := weighted
           _=8*(w p*dens e x p/p)*((t:ℝ)*(t:ℝ)^(-beta e x p)) := by ring
           _≤_ := bound'
           _=_ := by ring
  rw [sumFiltered]
  have summed := sum_le_sum per
  rw [sum_add_distrib,←mul_sum] at summed
  let S := J.filter (fun p => hit (2^e) p t)
  have uniq : S.card≤1 := card_le_one.mpr (by
    intro p pm q qm
    obtain ⟨pj,ph⟩ := mem_filter.mp pm
    obtain ⟨qj,qh⟩ := mem_filter.mp qm
    exact uniqueParent (par p pj).1 (par q qj).1 (par p pj).2.1 ph qh)
  have cost : (∑p∈J,if hit (2^e) p t then (8*T)*(M*c) else 0)=(S.card:ℝ)*((8*T)*(M*c)) := by
    rw [←sum_filter];simp [S]
  rw [cost] at summed
  by_cases present : ∃p∈J,p∣t
  · rw [if_pos present]
    have cap := mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤1 by exact_mod_cast uniq)
      (show 0≤8*T*(M*c) by positivity)
    change _≤8*T*c*(1+M)
    nlinarith only [summed,cap]
  · rw [if_neg present,add_zero,mul_one]
    have empty : S=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p pm;obtain ⟨pj,hitp⟩ := mem_filter.mp pm;exact present ⟨p,pj,hitp.1⟩)
    simpa only [empty,card_empty,Nat.cast_zero,zero_mul,add_zero,c,F,f,T] using summed

end FixedContentBand
#print axioms FixedContentBand.actual
