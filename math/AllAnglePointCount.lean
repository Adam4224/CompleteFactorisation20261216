module

public import PhysicalPointTest
public import PhysicalContentControls
public import PhysicalCentralRows

@[expose] public section

/-! Astra 6.2. A central row at an arbitrary angle and centre, with
the printed ordinary or complete semismooth test. The row count and
its arithmetic mean are derived from RH and Dirichlet GRH. -/
noncomputable section
namespace AllAnglePointCount
open Finset Filter Real FixedContentBand PhysicalPointTest ScalarContentBounds
open PhysicalContentSource PhysicalContentControls PhysicalCentralRows PhysicalPhases PhysicalSignedPhase
open SmoothRatios PhysicalSmoothProjection TiltedPrimeBand TiltedLimits PhasePooling ContentProjection
open scoped Classical BigOperators Topology

structure Parameters (T G γ : ℝ) (e X p : ℕ) : Prop where
  large : T≤ index e X p
  lower : index e X p≤log (((2^e:ℕ):ℝ))
  upper : log (((2^e:ℕ):ℝ))≤(index e X p)^4
  shift : log G≤log (((2^e:ℕ):ℝ))*(L (index e X p))^5/2
  tilt : 1-beta e X p≤γ

def ready {e : ℕ} (o : Request e) (T : ℝ) (P₀ h K X len : ℕ) (G γ : ℝ) : Prop :=
  match o with
  | .ordinary => Parameters T G γ e X 1
  | .band P _ _ _ _ _ => P₀≤P ∧ log h≤(P:ℝ)/8 ∧ 2*(K*(2*P))≤len ∧
      ∀p∈CompleteBandMoment.allowed P h,Parameters T G γ e X p

def factor {e : ℕ} (o : Request e) (K : ℕ) : ℝ :=
  match o with
  | .ordinary => 1
  | .band P ω _ _ _ _ => 1+(K.size:ℝ)*CompleteBandMoment.multiplier P ω

def cap {e : ℕ} (o : Request e) (h K X : ℕ) (G γ : ℝ) :=
  ScalarPopulations.loss h K*(inflation (2^e) G γ*(factor o K*ref o X h))

theorem bounded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃T : ℝ,∃P₀ : ℕ,∀(e x len h K X : ℕ) (o : Request e) (G γ : ℝ),
    64≤e → 0<h → 0<K → h.Coprime K → 2*(h*K)≤len → 0<X → 4*(len:ℝ)≤X →
    2*(X:ℝ)*((2^e:ℕ):ℝ)*(K:ℝ)/len≤G → ready o T P₀ h K X len G γ →
    ∀t,mean (cell x len h) (fun n => n.gcd K) (test o).read t≤cap o h K X G γ := by
  obtain ⟨u,ordinary⟩ := eventually_atTop.mp (PhysicalContentControls.ordinary rh)
  obtain ⟨v,_,marked⟩ := PhysicalContentControls.marked rh
  obtain ⟨P₀,primeCost⟩ := eventually_atTop.mp (PhysicalParentBand.charge rh grh)
  refine ⟨max u v,P₀,?_⟩
  intro e x len h K X o G γ wide hp kp cop size xp fits upper data t
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr xp
  have yp : 0<log (((2^e:ℕ):ℝ)) := log_pos (by exact_mod_cast (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : e≠0)))
  cases o with
  | ordinary =>
    let b := index e X 1
    have par : Parameters (max u v) G γ e X 1 := data
    have id : b*log (((2^e:ℕ):ℝ))=log (X:ℝ) := by
      change (log ((X:ℝ)/((1:ℕ):ℝ))/_)*_= _
      rw [div_mul_cancel₀ _ yp.ne'];simp
    have fc := ordinary b ((le_max_left _ _).trans par.large) e x len h K G γ wide hp kp cop size
    dsimp only at fc
    rw [id,exp_log Xp] at fc
    have slope : 1-saddle e (log (X:ℝ))≤γ := by simpa [beta] using par.tilt
    simpa [cap,factor,ref,FixedContentBand.dens,test,PhysicalSignedPhase.Test.read] using fc par.lower par.upper fits upper par.shift slope t
  | band P ω w above pos weights =>
    obtain ⟨old,hsize,wide',par⟩ := data
    let J := CompleteBandMoment.allowed P h
    have pp := (pow_pos (by decide : (0:ℕ)<2) e).trans_le above
    have primes (p) (pj : p∈CompleteBandMoment.band P) := (mem_filter.mp pj).2
    have band : J⊆Ioc P (2*P) := fun p pj => (mem_filter.mp (mem_filter.mp pj).1).1
    have has (p) (pj : p∈J) := (weights p (mem_filter.mp pj).1)
    let C := CompleteBandMoment.multiplier P ω
    have cz : 0≤C := by dsimp only [C,CompleteBandMoment.multiplier];positivity
    have cost := primeCost P old h ω hp hsize pos
    rw [←CompleteBandMoment.allowedEq] at cost
    have fc := marked e x len h K P X G γ C ω J w wide hp kp pp cop size wide' Xp pos band
      (fun p pj => ⟨primes _ (mem_filter.mp pj).1,has _ pj⟩) fits upper cost cz
      (fun p pj => ⟨(le_max_right _ _).trans (par p pj).large,(par p pj).lower,(par p pj).upper,(par p pj).shift,(par p pj).tilt⟩) t
    change mean _ _ (ScalarPopulations.marked _ (CompleteBandMoment.band P) w) t≤_
    rw [RetainedScalarCharge.unitBand _ _ _ _ _ _ _ _ primes]
    exact fc

theorem row (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃T C : ℝ,∃P₀ : ℕ,0≤C ∧ ∀(e h k K b X : ℕ) (o : Request e)
    (v : ℤ) (S : Finset ℤ) (c d G γ : ℝ),let m := h*k;let l := length d;let M := cap o h K X G γ
    64≤e → 0<h → 0<K → 0<m → 2*m≤l → k=K*b → h.Coprime K → supportedOn b h →
    0<X → 4*(l:ℝ)≤X → 2*(X:ℝ)*((2^e:ℕ):ℝ)*(K:ℝ)/l≤G → ready o T P₀ h K X l G γ →
    (∀i∈S,|((physical v m i:ℤ):ℝ)-c|≤d) →
    (∀s : ℤ,s=1 ∨ s= -1 → h.Coprime (residue (s*v) m)) →
    (∑i∈S,(test o).read (physical v m i).natAbs)≤
      2*(3*(l:ℝ)/(2*(m:ℝ))+2)*M+discrepancy (test o) C m (start c d) l+discrepancy (test o) C m (start (-c) d) l := by
  obtain ⟨T,P₀,raw⟩ := bounded rh grh
  obtain ⟨C,cz,rows⟩ := PhysicalCentralRows.fromGRH grh
  refine ⟨T,C,P₀,cz,?_⟩
  intro e h k K b X o v S c d G γ m l M wide hp kp mp size split cop sup xp fit upper data box unit
  have bp : 0<b := by by_contra! bz;have := Nat.eq_zero_of_le_zero bz;simp [m,split,this] at mp
  have ks : K≤k := split ▸ (by simpa using Nat.mul_le_mul_left K bp)
  have sz := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h ks)).trans size
  have avg (x t : ℕ) : average (CellPeriods.fibre x l h K t) (test o).read≤M :=
    raw e x l h K X o G γ wide hp kp cop sz xp fit upper data t
  have pos : 0≤M := (PhysicalPhaseBudget.positive (CellPeriods.fibre 0 l h K 0) _ (fun n => ((test o).unit n).1)).trans (avg 0 0)
  exact rows _ _ _ _ _ _ v S c d M pos mp size split cop sup box (fun s eq => ⟨unit s eq,avg _ _⟩)

end AllAnglePointCount
#print axioms AllAnglePointCount.row
