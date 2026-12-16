module

public import LateAuxiliaryRealizedMix
public import LateAuxiliaryOriginalResidual
public import LateAuxiliaryPhysicalPrimeMoments
import all AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Astra 6.2. The normalized signed square on the unified physical
late auxiliary law, using the actual completed word for every route. -/
noncomputable section
namespace LateAuxiliaryPhysicalSignedSquare
open Filter Real Finset IntegerInputScales FifthIncoming
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryProjectionReference LateAuxiliaryPhysicalLaw LateAuxiliaryPrimeMoments
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open OriginalFieldLaw FiniteExpectation PhysicalPointTest
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (weight)
open LateAuxiliaryResidualSites LateAuxiliaryResidualSquare LateAuxiliaryWeightedThin
open LateAuxiliaryRealizedMix (word fibre)
open AuxiliaryCompletedLaw (observed)
open PhysicalAuxiliaryCountLaw (completed)
open scoped Topology Classical BigOperators
open private admissibleLabel from AuxiliaryPrintedNativeMoments
set_option maxHeartbeats 11300000
set_option maxRecDepth 26000

def signedOnWord {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (o : Request (exponent j r N)) (xs : List (Option ℤ)) : ℝ :=
  observed (guardedCount p Q a s f o) (completed xs)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀S : Setup j N,S.row=r →
      S.p.Coprime S.q → N.Coprime S.p → (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      Irreducible S.binary → S.binary.Monic → S.binary.natDegree=S.n+2 →
      ∀o : Mode (parentExp j S.row N) (exponent j S.row N) ω ω0,
      let T := S.data
      let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
      let d := weightedReference S.q S.p o.ask
      ∀mp : 0<m, 1/8≤m →
      let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let E := fun Q (t : ℕ×ZMod S.q) xs=>signedOnWord S.p Q t.1 t.2 (S.base.form Q t.1) o.ask xs
      0<d ∧ J.mean (word T (fun Q t xs=>(E Q t xs/d)^2))≤(D N)^(-7*B N) := by
  have bp := (scalePos late r).1
  filter_upwards [LateAuxiliaryOriginalResidual.prospective rh grh late row ω ω0,
    LateAuxiliaryOriginalResidual.rate (j:=j),LateAuxiliaryProjectionReference.component rh grh late row ω ω0,
    LateAuxiliaryRootLaw.finite late,requestCaps late row,
    (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) bp).eventually_gt_atTop 2]
    with N rawSquare rate reserve law caps qmin
  intro S hRow pq tag rough irr mon bd o T m d mp mL J E
  subst r
  have qY := (caps S.q S.p S.qp S.ppos S.request).2.1
  have qKind : S.q=1 ∨ S.q.Prime ∧ 2<S.q := S.kind.imp_right (fun z=>⟨z.1,qmin.trans_le z.2⟩)
  have dL := reserve S.q S.p S.ppos S.kind S.request o
  have dp : 0<d := (exp_pos _).trans_le dL
  let P := fun Q (t : ℕ×ZMod S.q)=>fibre T Q t
  let F := fun Q (t : ℕ×ZMod S.q) z=>(guardedCount S.p Q t.1 t.2 (S.base.form Q t.1) o.ask z)^2
  let G := fun Q (t : ℕ×ZMod S.q)=>AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=t.1) N (S.base.form Q t.1) t.2 (F Q t)
  let M := fieldHeight j N
  have eql (Q : ℕ) (_Qm : Q∈fieldPrimes M) (t : ℕ×ZMod S.q) (tm : t∈labels S.q M Q) :
      (P Q t).mean (fun xs=>(E Q t xs)^2)=G Q t := by
    have h := law S.n S.q Q t.1 S.degree qY qKind (S.base.form Q t.1) t.2
      (admissibleLabel (S.kind.imp_right And.left) tm) (fun _=>0) (by simp)
    have pos : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=t.1) N (S.base.form Q t.1) t.2 :=
      (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr S.qp))).trans_le h.1
    let A := fun z : Option (Fin (S.n+2)→ℤ)=>(observed (guardedCount S.p Q t.1 t.2 (S.base.form Q t.1) o.ask) z)^2
    change (P Q t).mean (fun xs=>A (completed xs))=G Q t
    change (PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=t.1) N T.jp (S.base.form Q t.1) t.2).mean _=_
    rw [PhysicalAuxiliaryCountLaw.integrate N T.jp _ _ pos,
      AuxiliaryCompletedLaw.ofZero (Q:=Q) (r:=t.1) N (S.base.form Q t.1) t.2 A (by simp [A,observed])]
    rfl
  let A := diagCost N*(209*d)+(pairCost N*LateAuxiliaryOriginalResidual.priceOfThin/(FifthOwnRationalPopulation.mesh N:ℝ))*d^2+
    separatedCost N*(208*d^2)
  have num : avg S.q M (fun Q t=>weight N T.f Q t*(P Q t).mean (fun xs=>(E Q t xs)^2))≤3*A := by
    have c := avgMono (q:=S.q) (M:=M)
      (f:=fun Q t=>weight N T.f Q t*(P Q t).mean (fun xs=>(E Q t xs)^2))
      (g:=fun Q t=>weight N T.f Q t*G Q t) (fun Q hQ t ht=>(congrArg (fun z : ℝ=>weight N T.f Q t*z) (eql Q hQ t ht)).le)
    exact c.trans (rawSquare S.n S.q S.p S.degree S.ppos pq tag S.kind S.request rough S.binary irr mon bd S.base o)
  have observed : J.mean (word T (fun Q t xs=>(E Q t xs)^2))≤3*A/m := by
    rw [LateAuxiliaryRealizedMix.meanWord T mp]
    exact div_le_div_of_nonneg_right num mp.le
  have A0 : 0≤A := by
    have e := J.mean_nonneg (f:=word T (fun Q t xs=>(E Q t xs)^2)) (fun z _=>sq_nonneg _)
    have u := (le_div_iff₀ mp).mp (e.trans observed)
    linarith only [u]
  have Id : word T (fun Q t xs=>(E Q t xs/d)^2)=
      fun z=>(1/d^2)*word T (fun Q t xs=>(E Q t xs)^2) z := by
    funext z
    dsimp only [word]
    ring
  refine ⟨dp,?_⟩
  rw [Id,J.mean_scale]
  calc
    _ ≤ (1/d^2)*(3*A/m) := mul_le_mul_of_nonneg_left observed (div_nonneg zero_le_one (sq_nonneg _))
    _ ≤ (1/d^2)*(3*A/(1/8:ℝ)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) A0) (by norm_num) mL)
      (div_nonneg zero_le_one (sq_nonneg _))
    _ = 24*A/d^2 := by ring
    _ ≤ _ := rate d dL

end LateAuxiliaryPhysicalSignedSquare
#print axioms LateAuxiliaryPhysicalSignedSquare.original
