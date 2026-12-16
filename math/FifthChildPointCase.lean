module

public import FifthChildRootLaw
public import FifthChildPositiveRows
public import FifthChildSignedPair
public import FifthChildRationalGrid

@[expose] public section

/-! Astra 6.2. Observations and common-root geometry for actual first-child points. -/
noncomputable section
namespace FifthChildPointCase
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw PhysicalCoefficientGrid CoefficientPhaseLattice
open FifthSourceIdealPair (rationalHeight multiplier homogeneousScale castEvaluation)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem unitOfCoprimeHeight {d q y M V Q r N : ℕ} (Vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (s : ZMod q) {v : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (f : Fin (d+1)→ℤ)
    (coprimeHeight : N.Coprime (rationalHeight Q r v))
    (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (parity : IsCoprime (FieldIncidences.evaluation f v) (2:ℤ)) :
    IsCoprime (FieldIncidences.evaluation f v) (multiplier Q r v) := by
  let g := rationalHeight Q r v
  let F := FieldIncidences.evaluation f v
  have geq := hv.heightEquation
  have nc : N.Coprime g := coprimeHeight
  have bv := childDenominatorHeight Vc hQ s hv
  have reg : (Q:ZMod g)*(v.1:ZMod g)=(r:ZMod g)*v.2 := by
    have h := congrArg (fun a : ℕ => (a:ZMod g)) geq
    push_cast at h
    simpa only [ZMod.natCast_self,add_zero] using h
  have lifted :
      (Q:ZMod g)^d*(F:ZMod g)=(v.2:ZMod g)^d*(FieldIncidences.evaluation f (r,Q):ZMod g) := by
    dsimp only [F]
    rw [castEvaluation,castEvaluation,←homogeneousScale,←homogeneousScale,reg]
    dsimp only [Prod.fst,Prod.snd]
    rw [mul_comm (Q:ZMod g) v.2,mul_comm (r:ZMod g) v.2]
  have dc : ((g:ℤ)∣(Q:ℤ)^d*F-(v.2:ℤ)^d*(N:ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [lifted,anchor]
    push_cast
    ring
  obtain ⟨k,hk⟩ := dc
  have weighted : IsCoprime ((v.2:ℤ)^d*(N:ℤ)) (g:ℤ) :=
    (bv.isCoprime.pow_left).mul_left nc.isCoprime
  obtain ⟨u,w,eq⟩ := weighted
  have unit : IsCoprime F (g:ℤ) := by
    refine ⟨u*(Q:ℤ)^d,w-u*k,?_⟩
    linear_combination eq+u*hk
  have mh : multiplier Q r v=-(2*(g:ℤ)) := by
    have z : (Q:ℤ)*v.1+(g:ℤ)=(r:ℤ)*v.2 := by exact_mod_cast geq
    unfold multiplier
    linarith only [z]
  rw [mh]
  exact (parity.mul_right unit).neg_right

theorem roughUnit {d q y M V Q r N : ℕ} (Vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (s : ZMod q) {v : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (f : Fin (d+1)→ℤ)
    (rough : ∀ l : ℕ, l.Prime → l≤y → ¬l∣N)
    (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (parity : IsCoprime (FieldIncidences.evaluation f v) (2:ℤ)) :
    IsCoprime (FieldIncidences.evaluation f v) (multiplier Q r v) := by
  apply unitOfCoprimeHeight Vc hQ s hv f _ anchor parity
  by_contra h
  obtain ⟨l,lp,lN,lg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have lt := Nat.mem_smoothNumbers'.mp hv.smooth l lp lg
  exact rough l lp (Nat.lt_succ_iff.mp lt) lN

theorem angleRange {n q y M V Q r : ℕ} {s : ZMod q} {v w : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (hw : PointData q y M V Q r s w) (vw : v≠w) :
    let α := (v.1:ℝ)/v.2
    let β := (w.1:ℝ)/w.2
    (EvaluationPlane.sine (EvaluationPlane.row (n+2) α) (EvaluationPlane.row (n+2) β))⁻¹≤
      8*(V:ℝ)^2/|(sourceDet v w:ℝ)| := by
  intro α β
  have vb := hv.below
  have wb := hw.below
  have vs := hv.strip
  have ws := hw.strip
  have bp : 0<(v.2:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt vb)
  have cp : 0<(w.2:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt wb)
  have vs' : (12:ℝ)*v.1≤11*v.2 := by exact_mod_cast vs
  have ws' : (12:ℝ)*w.1≤11*w.2 := by exact_mod_cast ws
  have bound (a b : ℕ) (bp : 0<(b:ℝ)) (h : (12:ℝ)*a≤11*b) : |(a:ℝ)/b|≤11/12 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ bp).mpr (by nlinarith only [h])
  have Δ := (childPairDeterminant s hv hw vw).1
  have dn : (sourceDet v w:ℝ)≠0 := Int.cast_ne_zero.mpr Δ
  have ratio : α-β=(sourceDet v w:ℝ)/((v.2:ℝ)*(w.2:ℝ)) := by
    dsimp only [α,β,sourceDet]
    push_cast
    field_simp
  have ne : α≠β := fun h => (div_ne_zero dn (mul_pos bp cp).ne') (by rw [←ratio,h,sub_self])
  have den : (v.2:ℝ)*(w.2:ℝ)≤(V:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul (denominatorLe hv.denominator) (denominatorLe hw.denominator)
  have eq : |α-β|=|(sourceDet v w:ℝ)|/((v.2:ℝ)*(w.2:ℝ)) := by
    rw [ratio,abs_div,abs_of_pos (mul_pos bp cp)]
  calc
    _ ≤ 8/|α-β| := by
      rw [abs_sub_comm α β]
      exact EvaluationPlane.reciprocalSine n (bound _ _ bp vs') (bound _ _ cp ws') ne
    _ = 8*((v.2:ℝ)*(w.2:ℝ))/|(sourceDet v w:ℝ)| := by rw [eq,div_div_eq_mul_div]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left den (by norm_num)) (abs_nonneg _)

theorem cosetExact {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : V<q) (s : ZMod q) (hs : admissible q Q r s) {v : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (g : Geometry) (root : Root g n) (a : Input g n root)
    (ga : g.a=(v.1:ℤ)) (gb : g.b=(v.2:ℤ)) (rq : root.q=(q:ℤ))
    (ev : a.F=FieldIncidences.evaluation f v) (hv' : a.h=FifthSourceUnit.step Q r v)
    (c : Fin (n+2)→ℤ) :
    BinaryCoefficientLaw.target g c∈allowed g n root ↔ c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s := by
  have eventEq : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s ↔
      ((q:ℤ)∣FieldIncidences.evaluation f v+multiplier Q r v*ScalarCoefficientPlane.target n v.1 v.2 c) := by
    change FieldIncidences.isRoot _ q s.val ↔ _
    rw [←FifthSourceIdealPair.listedObservation,Int.ofNat_dvd_left]
    exact (FieldIncidences.rootAtSlope _ v (childDenominatorUnit qv hv) |>.trans
      (by rw [childPointSlope qv hv])).symm
  rw [eventEq]
  rw [FifthSourceIdealPair.pairAllowedResidue g n root c,rq]
  let j := ScalarCoefficientPlane.target n v.1 v.2 c
  let j₀ := ScalarCoefficientPlane.target n v.1 v.2 root.base
  let h := FifthSourceIdealPair.multiplier Q r v
  let F := FieldIncidences.evaluation f v
  have left (c' : Fin (n+2)→ℤ) : CoefficientPhaseLattice.left g n c' =
      ScalarCoefficientPlane.target n v.1 v.2 c' := by
    unfold CoefficientPhaseLattice.left
    rw [ga,gb]
  simp only [left]
  change ((q:ℤ)∣j-j₀) ↔ ((q:ℤ)∣F+h*j)
  have base : F+h*j₀=(q:ℤ)*a.x := by
    simpa only [ev,hv',rq,FifthSourceUnit.step,left,neg_mul,sub_neg_eq_add] using a.base₁
  have anchor : ((F+h*j₀:ℤ):ZMod q)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨a.x,base⟩
  have unit : (h:ZMod q)≠0 := childMultiplierModUnit q2 qv hs hv
  have transfer : ((F+h*j:ℤ):ZMod q)=(h:ZMod q)*((j-j₀:ℤ):ZMod q) := by
    push_cast at anchor ⊢
    calc
      _ = ((F:ZMod q)+(h:ZMod q)*(j₀:ZMod q))+(h:ZMod q)*((j:ZMod q)-(j₀:ZMod q)) := by ring
      _ = _ := by rw [anchor,zero_add]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,transfer]
  simp only [mul_eq_zero,unit,false_or]

def value {n : ℕ} (q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (c : Fin (n+2)→ℤ) : ℕ := ((FieldIncidences.evaluation
      (sampledForm Q r f (VectorCoefficientLaw.listed c)) v)/(q:ℤ)).natAbs

theorem testsAt {n q Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (g : Geometry) (root : Root g n) (a : Input g n root)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (rq : root.q=(q:ℤ)) (ev : a.F=FieldIncidences.evaluation f v) (ew : a.F'=FieldIncidences.evaluation f w)
    (hv : a.h=FifthSourceUnit.step Q r v) (hw : a.h'=FifthSourceUnit.step Q r w)
    (u t : ℕ→ℝ) (c : Fin (n+2)→ℤ) :
    CoefficientCellLaw.tests g n root a u t (BinaryCoefficientLaw.target g c)=
      u (value q Q r f v c)*t (value q Q r f w c) := by
  have recover := FifthSourceIdealPair.recoverPairTarget g n v w av bv aw bw c
  have l := congrArg Prod.fst recover
  have rgt := congrArg Prod.snd recover
  dsimp only [FifthSourceIdealPair.recoverPair,FifthSourceIdealPair.pairTarget,Prod.fst,Prod.snd] at l rgt
  unfold CoefficientCellLaw.tests CoefficientCellLaw.observed value
  rw [mul_comm ((g.b:ℚ)^(n+1)),mul_comm ((g.B:ℚ)^(n+1)),l,rgt,ev,ew,hv,hw,rq,
    FifthSourceIdealPair.listedObservation,FifthSourceIdealPair.listedObservation]
  simp only [FifthSourceUnit.step,neg_mul,sub_neg_eq_add]

theorem conditionalPlane {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : V<q) (s : ZMod q) (hs : admissible q Q r s) {v w : ℕ×ℕ}
    (pv : PointData q y M V Q r s v) (g : Geometry) (root : Root g n) (a : Input g n root)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (rq : root.q=(q:ℤ)) (ev : a.F=FieldIncidences.evaluation f v) (ew : a.F'=FieldIncidences.evaluation f w)
    (hv : a.h=FifthSourceUnit.step Q r v) (hw : a.h'=FifthSourceUnit.step Q r w) (u t : ℕ→ℝ) :
    FibreWeights.conditioned (CoefficientLaw.raw g.σ) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun c => u (value q Q r f v c)*t (value q Q r f w c))=
    FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
      (allowed g n root) (CoefficientCellLaw.tests g n root a u t) := by
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let G := allowed g n root
  let T := BinaryCoefficientLaw.target (n:=n) g
  have same (c) : T c∈G ↔ c∈E := cosetExact f q2 qv s hs pv g root a av bv rq ev hv c
  have mask (j : (Fin (n+2)→ℤ)→ℝ) (k : (ℚ×ℚ)→ℝ) (h : ∀c,k (T c)=j c) (c) :
      E.indicator j c=G.indicator k (T c) := by
    by_cases hit : c∈E
    · rw [Set.indicator_of_mem hit,Set.indicator_of_mem ((same c).mpr hit),h]
    · rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem (mt (same c).mp hit)]
  unfold FibreWeights.conditioned
  change (∑' c,CoefficientLaw.raw g.σ c*E.indicator _ c)/(∑' c,CoefficientLaw.raw g.σ c*E.indicator _ c)=
    (∑' c,CoefficientLaw.raw g.σ c*G.indicator _ (T c))/(∑' c,CoefficientLaw.raw g.σ c*G.indicator _ (T c))
  simp_rw [mask _ _ (testsAt f v w g root a av bv aw bw rq ev ew hv hw u t),mask _ (fun _ => 1) (fun _ => rfl)]
end FifthChildPointCase
#print axioms FifthChildPointCase.roughUnit
#print axioms FifthChildPointCase.conditionalPlane
