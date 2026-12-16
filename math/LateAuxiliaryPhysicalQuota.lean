module

public import LateAuxiliaryQuotaDensity
public import LateAuxiliaryExecutedSchedule

@[expose] public section

/-! Astra 6.2. The true local mean of a physical late auxiliary request
pays the three exact stopped-counter inequalities. -/
noncomputable section
namespace LateAuxiliaryPhysicalQuota
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryRawQuota
open OriginalMainCalibration (Mode)
open AuxiliaryPrintedNativeMoments (lowerConstant lowerConstant_pos)
open FifthChildRationalPopulation (rankSpace)
open PhysicalAuxiliaryCountLaw (tape)
open LateAuxiliaryRealizedFloor (hitsOnWord)
open scoped Classical BigOperators Topology
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 22000

abbrev ordinary (j N : ℕ) (r : Row) : Mode (parentExp j r N) (exponent j r N) 1 zero_lt_one :=
  .ordinary

def mean {j N n q : ℕ} {r : Row} (p Q a : ℕ) (s : ZMod q)
    (f : FieldIncidences.Form (n+2)) (jp : 0<N.size) : ℝ :=
  (tape (Q:=Q) (r:=a) N jp f s).mean (hitsOnWord p Q a s f (ordinary j N r).ask)

theorem atFibre (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {r : Row} (row : r∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=fieldDegree j N →
      0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N) →
      ∀(F : Polynomial (ZMod 2)),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (fieldHeight j N) F) (jp : 0<N.size),
      ∀Q∈fieldPrimes (fieldHeight j N),∀a∈offsets (fieldHeight j N),¬Q∣N →
      ∀s : ZMod q,(q=1 ∨ admissible q Q a s) →
    let m:=reference j r N q p
    let V:=widthAt j r N
    let P:=AuxiliaryTaggedPoints.points q p (baseCut j N) (fieldHeight j N) V Q a s
    let μ:=mean p Q a s (base.form Q a) jp (j:=j) (r:=r)
    m/2≤(P.card:ℝ) →
    0<μ ∧ ∀Ω Z K : Finset (ℕ×ℕ), μ/4≤(K.card:ℝ) → (Z.card:ℝ)≤3*μ/2 →
      (rankSpace Ω.card:ℝ)≤4*((V:ℝ)^2/((p:ℝ)*q))+2 →
      P.card≤4*inverse j N*K.card ∧ Z.card≤16*K.card ∧
        rankSpace Ω.card≤256*inverse j N*K.card := by
  let η:=LateAuxiliaryQuotaDensity.slack j
  let α:=lowerConstant
  have αp : 0<α := lowerConstant_pos
  have Kp : 0<8/α := div_pos (by norm_num) αp
  have ηp := LateAuxiliaryQuotaDensity.slackPos j
  filter_upwards [LateAuxiliaryQuotaDensity.covered rh late row (8/α) Kp,
    LateAuxiliaryRealizedFloor.original rh grh late row 1 zero_lt_one,
    LateAuxiliaryWeight.floor rh grh late row 0 1 η (by norm_num) zero_lt_one ηp,
    requestCaps late row] with N buy real site caps
  intro n q p inst deg pp tag kind req rough F mon irr bd base jp Q hQ a ha notDiv s ad m V P μ enough
  let o:=ordinary j N r
  let X:=LateAuxiliaryQuotaDensity.floor j r N
  let I:=inverse j N
  let u:=(V:ℝ)^2/((p:ℝ)*q)
  let d:=LateAuxiliaryWeight.actualDensity q Q a o.ask
  obtain ⟨mp,_,low,_,_,_⟩:=real n q p deg pp tag kind req rough F mon irr bd base o Q hQ a ha notDiv s ad jp
  have qp : 0<q := NeZero.pos q
  have qc := (caps q p qp pp req).2.1
  have df (v : ℕ×ℕ) (hv : v∈P) : X≤d v := by
    let b:=LateAuxiliaryWeight.pointSite (j:=j) (r:=r) pp hQ ha s hv
    let R:=LateAuxiliaryWindow.radius q b
    have R0 : 0≤R := by dsimp only [R,LateAuxiliaryWindow.radius,AuxiliaryPrintedEndpoint.outer]; positivity
    have trunc : R/(2*(childAt j r N:ℝ)^(0:ℝ))≤R := by rw [rpow_zero,mul_one];exact div_le_self R0 (by norm_num)
    exact (site q qp qc b R o trunc le_rfl).2
  have sum : (P.card:ℝ)*X≤LateAuxiliaryPhysicalCentre.siteSum q p Q a s o.ask := by
    change (P.card:ℝ)*X≤ if Q∣N then 0 else ∑v∈P,d v
    rw [if_neg notDiv]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=P) df
  have μcount : α*((P.card:ℝ)*X)≤μ :=
    (mul_le_mul_of_nonneg_left sum αp.le).trans low
  have Xp : 0<X := exp_pos _
  have Pr : 0<(P.card:ℝ) := (half_pos mp).trans_le enough
  have μp : 0<μ := (mul_pos αp (mul_pos Pr Xp)).trans_le μcount
  have μref : (α/2)*(m*X)≤μ := calc
    _ = α*((m/2)*X) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right enough Xp.le) αp.le).trans μcount
  obtain ⟨volume,inv⟩:=buy q p qp pp kind req
  have I0 : 0≤(I:ℝ) := Nat.cast_nonneg _
  have I1 : 1≤(I:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have pCost : (P.card:ℝ)≤(I:ℝ)*μ := by
    have a1 : 1≤(I:ℝ)*(α*X) := calc
      _ ≤ 8 := by norm_num
      _ = α*(8/α) := by field_simp [αp.ne']
      _ ≤ α*((I:ℝ)*X) := mul_le_mul_of_nonneg_left inv αp.le
      _ = _ := by ring
    have t : (P.card:ℝ)≤((I:ℝ)*(α*X))*P.card := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg (α:=ℝ) P.card)
    exact (t.trans_eq (by ring : ((I:ℝ)*(α*X))*P.card=(I:ℝ)*(α*(P.card*X)))).trans
      (mul_le_mul_of_nonneg_left μcount I0)
  have rawCost : 4*u≤(I:ℝ)*μ := by
    calc
      _ = (α/2)*((8/α)*u) := by field_simp [αp.ne'] <;> ring
      _ ≤ (α/2)*((I:ℝ)*(m*X)) := mul_le_mul_of_nonneg_left volume (by positivity)
      _ = (I:ℝ)*((α/2)*(m*X)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left μref I0
  refine ⟨μp,?_⟩
  intro Ω Z K keep upper rank
  have kpos : 0<K.card := Nat.cast_pos.mp ((div_pos μp (by norm_num)).trans_le keep)
  have IK : 1≤(I:ℝ)*K.card := one_le_mul_of_one_le_of_one_le I1 (Nat.one_le_cast.mpr kpos)
  have cap : (I:ℝ)*μ≤4*(I:ℝ)*K.card := by
    nlinarith only [mul_le_mul_of_nonneg_left keep I0]
  have pr : (P.card:ℝ)≤4*(I:ℝ)*K.card := pCost.trans cap
  have zz : (Z.card:ℝ)≤16*K.card := by linarith only [upper,keep,Nat.cast_nonneg (α:=ℝ) K.card]
  have rr : (rankSpace Ω.card:ℝ)≤256*(I:ℝ)*K.card := by
    nlinarith only [rank,rawCost,cap,IK]
  exact ⟨by exact_mod_cast pr,by exact_mod_cast zz,by exact_mod_cast rr⟩

end LateAuxiliaryPhysicalQuota
set_option linter.hashCommand false in
#print axioms LateAuxiliaryPhysicalQuota.atFibre
