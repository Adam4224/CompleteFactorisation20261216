module

public import PhysicalContentSource
public import PhysicalParentBand

@[expose] public section

/-! Astra 6.2. The ordinary and complete marked means on every physical
determinant-content fibre, including the exceptional compulsory-parent case. -/
noncomputable section
namespace PhysicalContentControls
open Finset Filter Real ScalarContentBounds ScalarPopulations
open ContentProjection SmoothRatios PhysicalSmoothProjection TiltedPrimeBand TiltedLimits PhysicalContentSource
open scoped Classical BigOperators Topology

theorem ordinary (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len h K : ℕ) (G γ : ℝ),64≤e → 0<h → 0<K → h.Coprime K → 2*(h*K)≤len →
      let y : ℕ := 2^e
      let Y := Real.log y
      let X := Real.exp (u*Y)
      u≤Y → Y≤u^4 → 4*(len:ℝ)≤X → 2*X*(y:ℝ)*(K:ℝ)/len≤G →
      Real.log G≤Y*(L u)^5/2 → 1-saddle e (u*Y)≤γ →
      ∀t,mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.ordinary y) t≤
        loss h K*(inflation y G γ*density y X) := by
  filter_upwards [divided rh] with u source
  intro e x len h K G γ wide hp kp hk size y Y X uy yu fit upper shift slope t
  have lp : 0<len := (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hp kp)).trans_le size
  have xp : 0<X := Real.exp_pos _
  have gz : 0≤G := (div_nonneg (by positivity) (Nat.cast_nonneg len)).trans upper
  have hz : 0≤ inflation y G γ := by unfold inflation;positivity
  apply ordinaryContent x len h K y (inflation y G γ) (density y X)
    (mul_nonneg hz (div_nonneg (Nat.cast_nonneg _) xp.le)) hp kp hk size _ t
  intro j dv
  have jp := Nat.pos_of_dvd_of_pos dv kp
  have jK := Nat.le_of_dvd kp dv
  have least : K≤h*K := by simpa using Nat.mul_le_mul_right K hp
  have one : 1≤(j:ℝ) := by exact_mod_cast jp
  have divj : 4*(len:ℝ)/j≤X := (div_le_self (by positivity) one).trans fit
  have scale : 2*X*(y:ℝ)*(j:ℝ)/len≤G :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr jK) (by positivity)) (Nat.cast_nonneg len)).trans upper
  exact source e x len j G γ wide jp ((Nat.mul_le_mul_left 2 (jK.trans least)).trans size) uy yu divj scale shift slope

theorem marked (rh : RiemannHypothesis) :
    ∃T : ℝ,0<T ∧ ∀(e x len h K P : ℕ) (X G γ C ω : ℝ) (J : Finset ℕ) (w : ℕ→ℝ),
    64≤e → 0<h → 0<K → 0<P → h.Coprime K → 2*(h*K)≤len → 2*(K*(2*P))≤len →
    0<X → 0<ω → J⊆Ioc P (2*P) → (∀p∈J,p.Prime ∧ ω≤w p ∧ w p≤1) →
    let y : ℕ := 2^e
    let Y := Real.log y
    let v (p : ℕ) := Real.log (X/p)/Y
    let ρ (p : ℕ) := PhysicalSmoothProjection.density y (X/p)
    let cost := (2*(P:ℝ))*(Real.exp 5/ω)/(J.card:ℝ)
    4*(len:ℝ)≤X → 2*X*(y:ℝ)*(K:ℝ)/len≤G → cost≤C → 0≤C →
    (∀p∈J,T≤v p ∧ v p≤Y ∧ Y≤(v p)^4 ∧ Real.log G≤Y*(L (v p))^5/2 ∧ 1-saddle e (Real.log (X/p))≤γ) →
    ∀t,mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.marked y J w) t≤
      loss h K*(inflation y G γ*((1+(K.size:ℝ)*C)*reference J w ρ)) := by
  obtain ⟨T,divB⟩ := eventually_atTop.mp (divided rh)
  obtain ⟨S,sp,comp⟩ := PhysicalParentBand.comparable rh
  refine ⟨max S T,sp.trans_le (le_max_left _ _),?_⟩
  intro e x len h K P X G γ C ω J w wide hp kp pp hk size size' xp op band ph y Y v ρ cost fit upper pay cz range t
  have yp : 0<Y := Real.log_pos (by exact_mod_cast (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : e≠0)))
  have gz : 0≤G := (div_nonneg (by positivity) (Nat.cast_nonneg len)).trans upper
  have az : 0≤ inflation y G γ := by unfold inflation;positivity
  have wz (p) (b : p∈J) : 0≤w p := op.le.trans (ph p b).2.1
  have dz (p) : 0≤ρ p := div_nonneg (Nat.cast_nonneg _) (div_nonneg xp.le (Nat.cast_nonneg _))
  have has (p) (jp : p∈J) : w p*ρ p≤C*reference J w ρ := by
    have co (p) (m : p∈J) (q) (hq : q∈J) : w p*ρ p≤(Real.exp 5/ω)*(w q*ρ q) := by
      obtain ⟨vc,vy,yv,_,_⟩ := range q hq
      have raw := comp e P p q X wide pp (band m) (band hq) xp ((le_max_left _ _).trans vc) vy yv
      have init : w p*ρ p≤ρ p := mul_le_of_le_one_left (dz p) (ph p m).2.2
      apply init.trans (raw.trans ?_)
      have rat : Real.exp 5≤(Real.exp 5/ω)*w q :=
        (div_mul_cancel₀ _ op.ne').symm.le.trans (mul_le_mul_of_nonneg_left (ph q hq).2.1 (div_nonneg (Real.exp_pos _).le op.le))
      exact (mul_le_mul_of_nonneg_right rat (dz q)).trans_eq (by ring)
    have absB := completeBand J w ρ (2*P) (Real.exp 5/ω) (div_nonneg (Real.exp_pos _).le op.le)
      (fun _ a => ⟨(ph _ a).1.pos,(mem_Ioc.mp (band a)).2⟩) (fun _ a => mul_nonneg (wz _ a) (dz _)) co jp
    push_cast at absB
    exact absB.trans (mul_le_mul_of_nonneg_right pay (referenceNonneg _ _ _ (fun q b => mul_nonneg (wz q b) (dz q))))
  apply weightedContent x len h K y J w ρ (inflation y G γ) C az cz hp kp hk size (fun p b => (ph p b).1) wz
    (fun p _ => dz p) _ has t
  intro j jk p part
  have jp := Nat.pos_of_dvd_of_pos jk kp
  have jK := Nat.le_of_dvd kp jk
  have p0 := (ph p part).1.pos
  let a := spacing j p
  have aj : p≤a ∧ a≤K*p := by
    by_cases dv : p∣j
    · simp only [a,spacing,if_pos dv];exact ⟨Nat.le_of_dvd jp dv,jK.trans (by simpa using Nat.mul_le_mul_left K p0)⟩
    · simp only [a,spacing,if_neg dv];exact ⟨by simpa using Nat.mul_le_mul_right p jp,Nat.mul_le_mul_right p jK⟩
  have aa := p0.trans_le aj.1
  have a2 : 2*a≤len := (Nat.mul_le_mul_left 2 (aj.2.trans (Nat.mul_le_mul_left K (mem_Ioc.mp (band part)).2))).trans size'
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr p0
  have ar : 0<(a:ℝ) := Nat.cast_pos.mpr aa
  have pfit : 4*(len:ℝ)/a≤X/(p:ℝ) := (div_le_div_iff₀ ar pr).mpr ((mul_le_mul_of_nonneg_right fit pr.le).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr aj.1) xp.le))
  have pscale : 2*(X/(p:ℝ))*(y:ℝ)*(a:ℝ)/len≤G := le_trans (b:=2*X*(y:ℝ)*(K:ℝ)/len) (div_le_div_of_nonneg_right (by
    have cap : (a:ℝ)≤(K:ℝ)*p := by exact_mod_cast aj.2
    have ld := mul_le_mul_of_nonneg_left cap (show 0≤2*X*(y:ℝ)/p by positivity)
    convert ld using 1
    all_goals field_simp [pr.ne']
    all_goals ring) (Nat.cast_nonneg _)) upper
  have eq : v p*Y=Real.log (X/p) := div_mul_cancel₀ _ yp.ne'
  obtain ⟨bt,vy,yv,lg,sl⟩ := range p part
  have ang := divB (v p) ((le_max_right _ _).trans bt) e x len a G γ wide aa a2
  dsimp only at ang
  rw [eq,Real.exp_log (div_pos xp pr)] at ang
  exact ang vy yv pfit pscale lg sl

end PhysicalContentControls
#print axioms PhysicalContentControls.ordinary
#print axioms PhysicalContentControls.marked
