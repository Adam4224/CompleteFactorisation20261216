module

public import PhysicalSmoothSieve
public import ShortBand

@[expose] public section

/-! Astra 6.2. The ordinary and parent-marked scalar projections with
their physical prefixes and parent-specific saddles. -/
noncomputable section
namespace PhysicalSmoothProjection
open Finset Real Filter SmoothRatios ScalarPopulations TiltedPrimeBand TiltedLimits
open ContentProjection MarkedSaddle SaddleFormula DeterminantExceptions
open scoped Classical Topology BigOperators

def density (y : ℕ) (X : ℝ) := Ψ y X/X

theorem nonnegPrecision {u : ℝ} (up : 0<u) : 0≤PhysicalSmoothWindow.precision u := by
  dsimp only [PhysicalSmoothWindow.precision,PhysicalSmoothWindow.constant,TiltedCentralScale.errorConst,TiltedCentralScale.k4]
  have := TiltedMoments.constantNonneg 3;positivity

/-- Take out the parent before tilting. Both natural-number endpoints
come from floors after division by the whole product. -/
theorem parentSegment (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len p a : ℕ),64≤e → 0<x → 0<p → 0<a →
      let y : ℕ := 2^e
      let Y := Real.log y
      let X := (x:ℝ)/p
      let r := (len:ℝ)/x
      let β := saddle e (Real.log X)
      let κ := (len:ℝ)*(density y X/p)*(a:ℝ)^(-β)
      u*Y=Real.log X → u≤Y → Y≤u^4 →
      Real.exp (-(eta u))≤r → r≤1/u → Real.log a≤Y*(L u)^5 →
      |((segment y x len (p*a)).card:ℝ)-κ|≤κ*PhysicalSmoothWindow.precision u := by
  filter_upwards [PhysicalSmoothWindow.fromRH rh] with u window
  intro e x len p a wide xp pp ap y Y X r β κ eq uy yu r0 r1 cut
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have ar : 0<(a:ℝ) := Nat.cast_pos.mpr ap
  have Xp : 0<X := div_pos xr pr
  have h := (window e r (Real.log a) wide uy yu r0 r1
    ((abs_of_nonneg (Real.log_natCast_nonneg a)).le.trans cut)).2
  change |(Ψ y ((1+r)*Real.exp (u*Y)*Real.exp (-Real.log a))-Ψ y (Real.exp (u*Y)*Real.exp (-Real.log a)))-
    r*Ψ y (Real.exp (u*Y))*Real.exp (-(saddle e (u*Y))*Real.log a)|≤_ at h
  rw [eq,Real.exp_log Xp,Real.exp_neg,Real.exp_log ar] at h
  have pow : Real.exp (-β*Real.log a)=(a:ℝ)^(-β) := by rw [Real.rpow_def_of_pos ar,mul_comm]
  have left : X*(a:ℝ)⁻¹=(x:ℝ)/(p*a:ℕ) := by dsimp only [X];push_cast;ring
  have right : (1+r)*X*(a:ℝ)⁻¹=((x+len:ℕ):ℝ)/(p*a:ℕ) := by
    dsimp only [X,r];push_cast;field_simp [xr.ne',pr.ne',ar.ne']
  have scale : r*Ψ y X*(a:ℝ)^(-β)=κ := by
    dsimp only [κ,r,X,density];field_simp [xr.ne',pr.ne'] <;> ring
  change |(Ψ y ((1+r)*X*(a:ℝ)⁻¹)-Ψ y (X*(a:ℝ)⁻¹))-r*Ψ y X*Real.exp (-β*Real.log a)|≤_ at h
  rw [left,right,←actualInterval,pow,scale] at h;exact h

theorem ordinary (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len z h s U k ν : ℕ) (γ A : ℝ),
      64≤e → 0<x → 0<len → 0<z → 0<h → s∣modulus z h → s≤U →
      let y : ℕ := 2^e
      let Y := Real.log y
      let r := (len:ℝ)/x
      let ρ := density y x
      let β := saddle e (Real.log x)
      let Q := modulus z h
      let ε := PhysicalSmoothWindow.precision u
      let δ := UniformPattern.error z k h U len γ A
      let V := shape ρ β h y Q s
      z≤y → u*Y=Real.log x → u≤Y → Y≤u^4 → Real.exp (-(eta u))≤r → r≤1/u →
      Real.log ((s*max (z^ν) y:ℕ):ℝ)≤Y*(L u)^5 → 0<γ → γ≤1/2 → γ*Real.log (2*(z:ℝ))≤A →
      -β≤ -1+γ → δ≤1/2 →
      |mean (cell x len h) (fun n => n.gcd Q) (ScalarPopulations.ordinary y) s-V|≤
        2*(ShortFormula.error h z ν β ε γ A+δ)*V := by
  filter_upwards [PhysicalSmoothSieve.segmentFrom rh,eventually_gt_atTop (0:ℝ)] with u piece up
  intro e x len z h s U k ν γ A wide xp lp zp hp sq su y Y r ρ β Q ε δ V zy eq uy yu r0 r1 cut gp gs sc ex small
  have sp := Nat.pos_of_dvd_of_pos sq (modulusPos z h)
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have norm : (len:ℝ)*ρ=r*Ψ y x := by dsimp only [ρ,r,density];ring
  apply ShortBand.ordinary y x len z h s U k ν ρ β ε γ A hp zp lp zy sq su
    (div_nonneg (Nat.cast_nonneg _) xr.le) (nonnegPrecision up) gp gs sc ex _ small
  intro d dp cap
  have sd := Nat.mul_pos sp dp
  have size := (Real.log_le_log (Nat.cast_pos.mpr sd) (by exact_mod_cast Nat.mul_le_mul_left s cap)).trans cut
  have val := piece e x len (s*d) wide xp sd eq uy yu r0 r1 size
  change |((segment y x len (s*d)).card:ℝ)-r*Ψ y x*((s*d:ℕ):ℝ)^(-β)|≤_ at val
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),←mul_assoc] at val
  rw [norm];apply val.trans_eq;ring

/-- The maximum is over actual parent centres, so no independence or
representative choice is used to aggregate their errors. -/
def bandPrecision (J : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  (insert 0 (J.image (fun p => PhysicalSmoothWindow.precision (v p)))).max' (insert_nonempty _ _)

theorem marked (rh : RiemannHypothesis) :
    ∃T : ℝ,0<T ∧ ∀(e x len z h s U k ν : ℕ) (J : Finset ℕ) (w : ℕ→ℝ) (γ A : ℝ),
      64≤e → 0<x → 0<len → 0<z → 0<h → s∣modulus z h → s≤U →
      let y : ℕ := 2^e
      let Y := Real.log y
      let X (p : ℕ) := (x:ℝ)/p
      let v p := Real.log (X p)/Y
      let r := (len:ℝ)/x
      let ρ p := density y (X p)
      let β p := saddle e (Real.log (X p))
      let Q := modulus z h
      let ε := bandPrecision J v
      let δ := UniformPattern.error z k h U len γ A
      let V p := (w p/p)*shape (ρ p) (β p) h y Q s
      z≤y → 0<γ → γ≤1/2 → γ*Real.log (2*(z:ℝ))≤A → δ≤1/2 →
      (∀p∈J,p.Prime ∧ y<p ∧ p.Coprime h ∧ 0≤w p ∧
        T≤v p ∧ v p≤Y ∧ Y≤(v p)^4 ∧ Real.exp (-(eta (v p)))≤r ∧ r≤1/(v p) ∧
        Real.log ((s*max (z^ν) y:ℕ):ℝ)≤Y*(L (v p))^5 ∧ -β p≤ -1+γ) →
      |mean (cell x len h) (fun n => n.gcd Q) (ScalarPopulations.marked y J w) s-∑p∈J,V p|≤
        ∑p∈J,2*(ShortFormula.error h z ν (β p) ε γ A+δ)*V p := by
  obtain ⟨T,good⟩ := eventually_atTop.mp (parentSegment rh)
  refine ⟨max T 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro e x len z h s U k ν J w γ A wide xp lp zp hp sq su y Y X v r ρ β Q ε δ V zy gp gs sc small par
  have εz : 0≤ε := le_max' _ _ (mem_insert_self _ _)
  have yp : 0<Y := Real.log_pos (by exact_mod_cast (show 1<(2^e:ℕ) from one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : e≠0)))
  have sp := Nat.pos_of_dvd_of_pos sq (modulusPos z h)
  apply ShortBand.markedBand y x len z h s U k ν J w ρ β ε γ A hp zp lp zy sq su εz gp gs sc
    (fun p a => ⟨(par p a).1,(par p a).2.1,(par p a).2.2.1⟩)
    (fun p a => (par p a).2.2.2.1) (fun _ _ => div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (fun p a => (par p a).2.2.2.2.2.2.2.2.2.2) _ small
  intro p ph d dp cap
  obtain ⟨prime,_,_,_,vt,vy,yv,r0,r1,cut,_⟩ := par p ph
  have sd := Nat.mul_pos sp dp
  have size := (Real.log_le_log (Nat.cast_pos.mpr sd) (by exact_mod_cast Nat.mul_le_mul_left s cap)).trans cut
  have val := good (v p) ((le_max_left _ _).trans vt) e x len p (s*d) wide xp prime.pos sd
    (div_mul_cancel₀ _ yp.ne') vy yv r0 r1 size
  have norm : 0≤(len:ℝ)*(ρ p/p)*(s:ℝ)^(-β p)*(d:ℝ)^(-β p) := by
    have dz : 0≤ρ p := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    positivity
  have mem : PhysicalSmoothWindow.precision (v p)∈insert 0 (J.image (fun p => PhysicalSmoothWindow.precision (v p))) :=
    mem_insert_of_mem (mem_image.mpr ⟨p,ph,rfl⟩)
  have le : PhysicalSmoothWindow.precision (v p)≤ε := le_max' _ _ mem
  change |((segment y x len (p*(s*d))).card:ℝ)-(len:ℝ)*(ρ p/p)*((s*d:ℕ):ℝ)^(-β p)|≤_ at val
  have expand : ((s*d:ℕ):ℝ)^(-β p)=(s:ℝ)^(-β p)*(d:ℝ)^(-β p) := by
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rw [expand,←mul_assoc ((len:ℝ)*(ρ p/p)) ((s:ℝ)^(-β p))] at val
  exact val.trans ((mul_le_mul_of_nonneg_left le norm).trans_eq (by ring))

end PhysicalSmoothProjection
#print axioms PhysicalSmoothProjection.ordinary
#print axioms PhysicalSmoothProjection.parentSegment
#print axioms PhysicalSmoothProjection.marked
