module

public import LateAuxiliaryResidualSites
public import LateAuxiliaryWeightedThin
public import LateAuxiliaryPhysicalCentre

@[expose] public section

/-! Astra 6.2. Expand the actual coefficient square with the density
weights still attached to each site and physical angular pair. -/
noncomputable section
namespace LateAuxiliaryResidualSquare
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow LateAuxiliaryWeight
open LateAuxiliaryPhysicalCentre LateAuxiliaryWeightedThin
open FifthWindowCase (baseForm)
open PhysicalPointTest AuxiliaryPrintedScales
open OriginalMainCalibration (Mode)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 8800000
set_option maxRecDepth 21000

private theorem weightedSquare {d : ℕ} (N : ℕ) (E : ((Fin d→ℤ)→ℝ)→ℝ)
    (S : Finset (ℕ×ℕ)) (T : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) (δ : (ℕ×ℕ)→ℝ) (A B C : ℝ)
    (summation : ∀(J : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (g : ((ℕ×ℕ)×(ℕ×ℕ))→(Fin d→ℤ)→ℝ),
      E (fun z=>∑p∈J,g p z)=∑p∈J,E (g p))
    (C0 : 0≤C) (δ0 : ∀v∈S,0≤δ v)
    (diag : ∀v∈S,E (fun z=>T v z*T v z)≤A*δ v)
    (near : ∀v∈S,∀w∈S,v≠w → E (fun z=>T v z*T w z)≤B*δ v*δ w)
    (far : ∀v∈S,∀w∈S,v≠w → 1/(ShortDescent.angleBins N:ℝ)≤FifthOwnFieldCount.slopeGap v w →
      E (fun z=>T v z*T w z)≤C*δ v*δ w) :
    E (fun z=>(∑v∈S,T v z)^2) ≤
      A*(∑v∈S,δ v)+B*(∑z∈FifthOwnFieldCount.closePairs N S,δ z.1*δ z.2)+C*(∑v∈S,δ v)^2 := by
  let P := FifthOwnFieldCount.closePairs N S
  let F (p : (ℕ×ℕ)×(ℕ×ℕ)) := if p.1=p.2 then δ p.1 else 0
  let G (p : (ℕ×ℕ)×(ℕ×ℕ)) := if p∈P then δ p.1*δ p.2 else 0
  have eq : (fun z => (∑v∈S,T v z)^2)=(fun z => ∑p∈(S ×ˢ S),T p.1 z*T p.2 z) := by
    funext z
    rw [pow_two,sum_product,sum_mul]
    simp only [mul_sum]
  rw [eq,summation]
  have part (p : (ℕ×ℕ)×(ℕ×ℕ)) (hp : p∈S ×ˢ S) :
      E (fun z=>T p.1 z*T p.2 z) ≤ A*F p+B*G p+C*(δ p.1*δ p.2) := by
    obtain ⟨v,w⟩ := mem_product.mp hp
    have pos := mul_nonneg C0 (mul_nonneg (δ0 _ v) (δ0 _ w))
    by_cases h : p.1=p.2
    · have no : p∉P := fun z=>(mem_filter.mp z).2.1 h
      simp only [F,G,if_pos h,if_neg no,mul_zero,add_zero]
      rw [←h]
      exact (diag _ v).trans (le_add_of_nonneg_right (mul_nonneg C0 (mul_nonneg (δ0 _ v) (δ0 _ v))))
    · by_cases l : p∈P
      · simp only [F,G,if_neg h,if_pos l,mul_zero,zero_add]
        simpa only [mul_assoc] using (near _ v _ w h).trans (le_add_of_nonneg_right pos)
      · simp only [F,G,if_neg h,if_neg l,mul_zero,zero_add]
        have gap : 1/(ShortDescent.angleBins N:ℝ)≤FifthOwnFieldCount.slopeGap p.1 p.2 :=
          le_of_not_gt (fun x=>l (mem_filter.mpr ⟨hp,h,x⟩))
        simpa only [mul_assoc] using far _ v _ w h gap
  apply (sum_le_sum part).trans_eq
  simp only [sum_add_distrib,←mul_sum]
  have diagSum : (∑p∈(S ×ˢ S),F p)=∑v∈S,δ v := by
    rw [sum_product]
    apply sum_congr rfl
    intro v hv
    dsimp only [F]
    rw [sum_eq_single v]
    · simp
    · intro w _ h
      exact if_neg h.symm
    · exact fun bad=>(bad hv).elim
  have nearSum : (∑p∈(S ×ˢ S),G p)=∑p∈P,δ p.1*δ p.2 := by
    dsimp only [G]
    rw [←sum_filter]
    congr 1
    ext p
    rw [mem_filter]
    exact ⟨And.right,fun hp=>⟨(mem_filter.mp hp).1,hp⟩⟩
  have fullSum : (∑p∈(S ×ˢ S),δ p.1*δ p.2)=(∑v∈S,δ v)^2 := by
    rw [sum_product,pow_two,sum_mul]
    simp only [mul_sum]
  rw [diagSum,nearSum,fullSum]

def separatedCost (N : ℕ) : ℝ :=
  (D N)^(-8*B N+800001)+(D N)^(-8*B N)

def guardedCount {j : ℕ} {r : Row} {N n q : ℕ} (p Q a : ℕ) (s : ZMod q)
    (f : FieldIncidences.Form (n+2)) (o : Request (exponent j r N)) (z : Fin (n+2)→ℤ) : ℝ :=
  if Q∣N then 0 else ∑v∈points (j:=j) (r:=r) (N:=N) q p Q a s,
    LateAuxiliaryResidualSites.observable (q:=q) (Q:=Q) (a:=a) f o v z

theorem conditional (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {j : ℕ} (late : 12≤j) {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q a : ℕ),
      n+2=fieldDegree j N → 0<p → N.Coprime p →
      (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      let M := fieldHeight j N
      Q∈fieldPrimes M → a∈offsets M → (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(B₂ : Polynomial (ZMod 2)), Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n M B₂),∀s : ZMod q,(q=1 ∨ admissible q Q a s) →
      ∀o : Mode (parentExp j r N) (exponent j r N) ω ω0,
      let f := base.form Q a
      let E := AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=a) N f s
      let S := siteSum q p Q a s o.ask
      E (fun z=>(guardedCount p Q a s f o.ask z)^2)≤
        LateAuxiliaryResidualSites.diagCost N*S+
          LateAuxiliaryResidualSites.pairCost N*closeWeight q p Q o.ask (a,s)+separatedCost N*S^2 := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryResidualSites.actual rh grh late row ω ω0,
    PhysicalLateAuxiliarySignedPair.original rh grh late row ω ω0,
    LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1,geometry] with N all far tape caps low big geo
  intro n q p Q a deg pp tag kind req M hQ ha rough B₂ irr mon bd base s ad o f E S
  have qp : 0<q := kind.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have qY := (caps q p qp pp req).2.1
  have qKind : q=1 ∨ q.Prime ∧ 2<q := kind.imp_right (fun z=>⟨z.1,low.trans_le z.2⟩)
  have measures := tape n q Q a deg qY qKind f s ad (fun _=>0) (by simp)
  have mp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le measures.1
  have j0 : 0<N.size := big
  let P := points (j:=j) (r:=r) (N:=N) q p Q a s
  let δ := actualDensity q Q a o.ask
  let T := LateAuxiliaryResidualSites.observable (q:=q) (Q:=Q) (a:=a) f o.ask
  let A := LateAuxiliaryResidualSites.diagCost N
  let B := LateAuxiliaryResidualSites.pairCost N
  let C := separatedCost N
  have dp := zero_lt_one.trans_le geo.1
  have B0 : 0≤B := by dsimp only [B,LateAuxiliaryResidualSites.pairCost];positivity
  have C0 : 0≤C := add_nonneg (rpow_nonneg dp.le _) (rpow_nonneg dp.le _)
  have δ0 (v : ℕ×ℕ) : 0≤δ v := refNonneg _ _ _
  by_cases branch : Q∣N
  · simp only [guardedCount,if_pos branch,zero_pow (by decide : (2:ℕ)≠0),S,siteSum,mul_zero,zero_add,add_zero]
    have y := AuxiliarySquareExpansion.constant (Q:=Q) (r:=a) j0 f s mp le_rfl
    apply y.trans (mul_nonneg B0 _)
    unfold closeWeight
    exact sum_nonneg (fun v _=>mul_nonneg (δ0 v.1) (δ0 v.2))
  have S_eq : S=∑v∈P,δ v := if_neg branch
  obtain ⟨anchor,digits,bits,eval,poly⟩ := base.valid Q hQ a ha
  have bin : Irreducible (baseForm 2 f) := poly.symm ▸ irr
  have mon' : (baseForm 2 f).Monic := poly.symm ▸ mon
  have bd' : (baseForm 2 f).natDegree=n+2 := poly.symm ▸ bd
  have near := all n q p Q a (base.c Q a) (base.e Q a) deg pp tag kind req hQ ha rough
    (deg ▸ anchor) (deg ▸ digits) bits eval bin mon' bd' s ad o
  have sep (v : ℕ×ℕ) (vm : v∈P) (w : ℕ×ℕ) (wm : w∈P) (ne : v≠w)
      (gap : 1/(ShortDescent.angleBins N:ℝ)≤FifthOwnFieldCount.slopeGap v w) :
      E (fun z=>T v z*T w z)≤C*δ v*δ w := by
    have b := far n q p Q a (base.c Q a) (base.e Q a) deg pp tag kind req hQ ha rough
      (deg ▸ anchor) (deg ▸ digits) bits eval bin mon' bd' s ad v vm w wm ne gap o o
    have q := (le_abs_self _).trans b.2.2.2.2.2
    change E (fun z=>T v z*T w z)≤δ v*δ w*C at q
    exact q.trans_eq (by ring)
  have h := weightedSquare N E P T δ A B C (AuxiliarySquareExpansion.sum (Q:=Q) (r:=a) N f s)
    C0 (fun v _=>δ0 v) near.1 near.2 sep
  rw [S_eq]
  simpa only [guardedCount,if_neg branch] using! h

end LateAuxiliaryResidualSquare
#print axioms LateAuxiliaryResidualSquare.conditional
