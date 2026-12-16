module

public import LateAuxiliaryResidualRates

@[expose] public section

/-! Astra 6.2. Full squared centred residual on the original shared
auxiliary field, on every physically generated row of a fixed late schedule. -/
noncomputable section
namespace LateAuxiliaryOriginalResidual
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryPhysicalCentre LateAuxiliaryWeightedThin LateAuxiliaryProjectionReference
open LateAuxiliaryResidualSquare LateAuxiliaryResidualSites
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open FifthOwnRationalPopulation (mesh)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 23000

def priceOfThin : ℝ := 52*capFactor^2*LateAuxiliaryThinGrid.cellConstant

private theorem nonnegPrices (N : ℕ) (D0 : 0≤D N) :
    0≤diagCost N ∧ 0≤pairCost N ∧ 0≤separatedCost N := by
  have K0 := rpow_nonneg D0 (18000:ℝ)
  have U0 : 0≤LateAuxiliaryResidualSites.price N := by
    unfold LateAuxiliaryResidualSites.price
    have p0 := rpow_nonneg D0 (300000:ℝ)
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) p0) zero_le_one)) zero_le_one
  refine ⟨?_,?_,?_⟩
  · exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) U0) zero_le_one) K0
  · unfold pairCost
    positivity
  · exact add_nonneg (rpow_nonneg D0 _) (rpow_nonneg D0 _)

private theorem capTotal {A C T m E : ℝ}
    (m0 : 0<m) (A0 : 0≤A) (C0 : 0≤C) (T0 : 0≤T)
    (a : (3*24*209:ℝ)*A/m≤E)
    (t : 3*24*T≤E)
    (c : (3*24*208:ℝ)*C≤E) :
    24*(A*(209*m)+T*m^2+C*(208*m^2))/m^2≤E := by
  apply (div_le_iff₀ (sq_pos_of_pos m0)).mpr
  have aa := (div_le_iff₀ m0).mp a
  have aa' := mul_le_mul_of_nonneg_right aa m0.le
  have tt := mul_le_mul_of_nonneg_right t (sq_nonneg m)
  have cc := mul_le_mul_of_nonneg_right c (sq_nonneg m)
  nlinarith only [aa',tt,cc,A0,C0,T0]

theorem rate {j : ℕ} :
    ∀ᶠ N : ℕ in atTop,∀m : ℝ,exp (reserve j*H N)≤m →
      24*(diagCost N*(209*m)+(pairCost N*priceOfThin/(mesh N:ℝ))*m^2+
        separatedCost N*(208*m^2))/m^2≤(D N)^(-7*B N) := by
  have hc : 0<priceOfThin := by unfold priceOfThin capFactor LateAuxiliaryThinGrid.cellConstant;positivity
  have reserve := LateAuxiliaryRows.reservePos j
  filter_upwards [LateAuxiliaryResidualRates.polynomial,LateAuxiliaryResidualRates.separated,geometry,
    LateAuxiliaryRates.expPrice (3*24*209) 650000 (LateAuxiliarySchedule.reserve j) (by norm_num) (by norm_num) reserve,
    LateAuxiliaryRates.meshPrice (3*24*priceOfThin) 650000 (by positivity) (by norm_num)
    ] with N poly sep geo eprice mprice
  intro m ml
  have m0 : 0<m := (exp_pos _).trans_le ml
  have ⟨A0,C0,S0⟩ := nonnegPrices N (zero_le_one.trans geo.1)
  have diag : (3*24*209:ℝ)*diagCost N/m≤(D N)^(-7*B N) := by
    calc
      _ ≤ (3*24*209:ℝ)*(D N)^(650000:ℝ)/m := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left poly.1 (by norm_num)) m0.le
      _ ≤ (3*24*209:ℝ)*(D N)^(650000:ℝ)/exp (LateAuxiliarySchedule.reserve j*H N) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) (exp_pos _) ml
      _ = (3*24*209:ℝ)*(D N)^(650000:ℝ)*exp (-LateAuxiliarySchedule.reserve j*H N) := by
        rw [neg_mul,exp_neg,div_eq_mul_inv]
      _ ≤ _ := eprice
  have thin : 3*24*(pairCost N*priceOfThin/(mesh N:ℝ))≤(D N)^(-7*B N) := by
    calc
      _ = (3*24*priceOfThin)*pairCost N/(mesh N:ℝ) := by ring
      _ ≤ (3*24*priceOfThin)*(D N)^(650000:ℝ)/(mesh N:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left poly.2 (by positivity)) (Nat.cast_nonneg _)
      _ ≤ _ := mprice
  exact capTotal m0 A0 S0 (div_nonneg (mul_nonneg C0 hc.le) (Nat.cast_nonneg _)) diag thin sep

theorem prospective (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N → 0<p → p.Coprime q → N.Coprime p →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(B₂ : Polynomial (ZMod 2)), Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) B₂),
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let M := fieldHeight j N
      let m := weightedReference q p o.ask
      let E := fun Q (t : ℕ×ZMod q)=>AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=t.1) N (base.form Q t.1) t.2
        (fun z=>(guardedCount p Q t.1 t.2 (base.form Q t.1) o.ask z)^2)
      let weight := AuxiliaryPrintedNativeMoments.weight (q:=q) N base.form
      avg q M (fun Q t=>weight Q t*E Q t)≤
        3*(diagCost N*(209*m)+(pairCost N*priceOfThin/(mesh N:ℝ))*m^2+
          separatedCost N*(208*m^2)) := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryResidualSquare.conditional rh grh late row ω ω0,
    LateAuxiliaryResidualRates.siteMoments rh grh late row ω ω0,
    LateAuxiliaryWeightedThin.prospective rh grh late row ω ω0,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2,geometry] with N point moments thin tape caps qmin geo
  intro n q p inst deg pp pq tag kind req rough B₂ irr mon bd base o M m E weight
  have qp := NeZero.pos q
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have ⟨A0,C0,S0⟩ := nonnegPrices N (zero_le_one.trans geo.1)
  let F := fun Q (t : ℕ×ZMod q)=>siteSum q p Q t.1 t.2 o.ask
  let G := fun Q (t : ℕ×ZMod q)=>closeWeight q p Q o.ask t
  have h (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      weight Q t*E Q t≤3*(diagCost N*F Q t+pairCost N*G Q t+separatedCost N*(F Q t)^2) := by
    have ad : q=1 ∨ admissible q Q t.1 t.2 := by
      rcases kind with eq|⟨pr,_⟩
      · exact Or.inl eq
      · letI : Fact q.Prime := ⟨pr⟩
        exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
    have ha := (mem_product.mp (mem_filter.mp ht).1).1
    have p := point n q p Q t.1 deg pp tag kind req hQ ha rough B₂ irr mon bd base t.2 ad o
    have model := tape n q Q t.1 deg qY qKind (base.form Q t.1) t.2 ad (fun _=>0) (by simp)
    have qp' : 0<(q:ℝ) := Nat.cast_pos.mpr qp
    have mass0 : 0≤AuxiliarySquareExpansion.mass (Q:=Q) (r:=t.1) N (base.form Q t.1) t.2 :=
      (div_pos zero_lt_one (mul_pos (by norm_num) qp')).le.trans model.1
    have w0 : 0≤weight Q t := mul_nonneg qp'.le mass0
    have f0 : 0≤F Q t := by
      dsimp only [F]
      unfold siteSum
      split
      · exact le_rfl
      · exact sum_nonneg (fun _ _=>refNonneg _ _ _)
    have g0 : 0≤G Q t := by
      dsimp only [G]
      unfold closeWeight
      exact sum_nonneg (fun _ _=>mul_nonneg (refNonneg _ _ _) (refNonneg _ _ _))
    have K0 : 0≤diagCost N*F Q t+pairCost N*G Q t+separatedCost N*(F Q t)^2 :=
      add_nonneg (add_nonneg (mul_nonneg A0 f0) (mul_nonneg C0 g0)) (mul_nonneg S0 (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left p w0).trans (mul_le_mul_of_nonneg_right model.2.1 K0)
  have u := avgMono (q:=q) (M:=M) h
  rw [avgScale q M 3,avgAdd,avgAdd,avgScale q M (diagCost N) F,avgScale q M (pairCost N) G,
    avgScale q M (separatedCost N) (fun Q t=>(F Q t)^2)] at u
  obtain ⟨a,b⟩ := moments q p pp pq kind req o
  have t := thin q p pp pq kind req o
  have t' : avg q M G≤priceOfThin*m^2/(mesh N:ℝ) := t
  have u' := add_le_add (add_le_add (mul_le_mul_of_nonneg_left a A0) (mul_le_mul_of_nonneg_left t' C0))
    (mul_le_mul_of_nonneg_left b S0)
  exact u.trans ((mul_le_mul_of_nonneg_left u' (by norm_num)).trans_eq (by ring))

theorem marked (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [Fact q.Prime],n+2=fieldDegree j N →
      0<p → p.Coprime q → N.Coprime p → baseCut j N≤q → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(B₂ : Polynomial (ZMod 2)), Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) B₂)
        (large : 64≤N.size) (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      let M := fieldHeight j N
      let u := AuxiliaryActualRootLaw.sampler N large
      let m := weightedReference q p o.ask
      let mass := markedMean u M base.form (fun _ _ (_ : ZMod q) _=>1)
      1/8≤mass ∧ mass≤3 ∧
      markedMean u M base.form (fun Q a (s : ZMod q) xs=>
        (guardedCount p Q a s (base.form Q a) o.ask (PhysicalFiniteSampler.decode (n+2) xs))^2)/(mass*m^2)≤
        (D N)^(-7*B N) := by
  have bp := (scalePos late r).1
  filter_upwards [prospective rh grh late row ω ω0,rate (j:=j),
    LateAuxiliaryProjectionReference.component rh grh late row ω ω0,
    LateAuxiliaryMarkNormalization.original rh late,LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2,geometry] with N raw rate reserve masses tape caps qmin geo
  intro n q p inst deg pp pq tag yq req rough B₂ irr mon bd base large o M u m mass
  have qp := inst.out.pos
  have qc := (caps q p qp pp req).2.1
  have q2 := qmin.trans_le yq
  have h := masses n q deg yq qc large base.form
  have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le h.1
  have mL : exp (LateAuxiliarySchedule.reserve j*H N)≤m := reserve q p pp (Or.inr ⟨inst.out,yq⟩) req o
  have m0 : 0<m := (exp_pos _).trans_le mL
  have positive (Q : ℕ) (_hQ : Q∈fieldPrimes M) (a : ℕ) (_ha : a∈offsets M)
      (s : ZMod q) (ad : admissible q Q a s) :
      0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (base.form Q a) s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le
      (tape n q Q a deg qc (Or.inr ⟨inst.out,q2⟩) (base.form Q a) s (Or.inr ad) (fun _=>0) (by simp)).1
  let F := fun Q a (s : ZMod q) z=>(guardedCount p Q a s (base.form Q a) o.ask z)^2
  have eq := AuxiliaryPrintedNativeMoments.markedTape large base.form F positive
  refine ⟨h.1,h.2.1,?_⟩
  change markedMean u M base.form (fun Q a (s : ZMod q) xs=>F Q a s (PhysicalFiniteSampler.decode (n+2) xs))/(mass*m^2)≤_
  rw [←eq]
  have b := raw n q p deg pp pq tag (Or.inr ⟨inst.out,yq⟩) req rough B₂ irr mon bd base o
  let A := diagCost N*(209*m)+(pairCost N*priceOfThin/(mesh N:ℝ))*m^2+separatedCost N*(208*m^2)
  have A0 : 0≤A := by
    obtain ⟨a,c,s⟩ := nonnegPrices N (zero_le_one.trans geo.1)
    have h0 : 0≤priceOfThin := by unfold priceOfThin capFactor LateAuxiliaryThinGrid.cellConstant;positivity
    exact add_nonneg (add_nonneg (mul_nonneg a (mul_nonneg (by norm_num) m0.le))
      (mul_nonneg (div_nonneg (mul_nonneg c h0) (Nat.cast_nonneg _)) (sq_nonneg m)))
      (mul_nonneg s (mul_nonneg (by norm_num) (sq_nonneg m)))
  have r := rate m mL
  calc
    _ ≤ 3*A/(mass*m^2) := div_le_div_of_nonneg_right b (mul_nonneg mp.le (sq_nonneg m))
    _ ≤ 3*A/((1/8:ℝ)*m^2) := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) A0)
      (mul_pos (by norm_num) (sq_pos_of_pos m0)) (mul_le_mul_of_nonneg_right h.1 (sq_nonneg m))
    _ = 24*A/m^2 := by ring
    _ ≤ _ := r

end LateAuxiliaryOriginalResidual
#print axioms LateAuxiliaryOriginalResidual.prospective
#print axioms LateAuxiliaryOriginalResidual.marked
