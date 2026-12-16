module

public import AuxiliaryRationalSquare
public import OriginalMainLocalCount
public import FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. Signed auxiliary count on the original coefficient and
rational draws, with an anchored binary base chosen before the mark. -/
noncomputable section
namespace AuxiliaryLocalCount
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra FifthIncomingPublic
open OriginalMainCalibration OriginalUniformSignedScales ActualFieldDegree AuxiliaryPrintedScales
open AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryDividedAnchors AuxiliarySignedScales
open AuxiliaryPointDensity (radius)
open AuxiliaryTaggedPoints (points)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open PhysicalPointTest
open scoped Topology Classical BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

def density {e : ℕ} (N q Q r : ℕ) (o : Request e) (v : ℕ×ℕ) :=
  PhysicalPointTest.ref o ⌊radius d N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs

def references {e : ℕ} (R : Row) (N q p : ℕ) [NeZero q] (o : Request e) : Finset ℝ :=
  let M := height d N
  let V := alphabet d (value R.width) N
  insert (exp ((1/10^9:ℝ)*H N)/AuxiliaryTwentyReferences.ref R N q p) ((fieldPrimes M).biUnion (fun Q=>
    (offsets M).biUnion (fun r=>(univ : Finset (ZMod q)).biUnion (fun s=>
      (points q p (alphabet mainD a N) M V Q r s).image (density N q Q r o)))))

def envelope {e : ℕ} (R : Row) (N q p : ℕ) [NeZero q] (o : Request e) :=
  (references R N q p o).max' (by exact insert_nonempty _ _)

theorem bound {e : ℕ} (R : Row) (N q p : ℕ) [NeZero q] (o : Request e) {Q r : ℕ} (s : ZMod q)
    (hQ : Q∈fieldPrimes (height d N)) (hr : r∈offsets (height d N)) {v : ℕ×ℕ}
    (hv : v∈points q p (alphabet mainD a N) (height d N) (alphabet d (value R.width) N) Q r s) :
    density N q Q r o v≤envelope R N q p o := by
  apply le_max'
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨Q,hQ,mem_biUnion.mpr ⟨r,hr,
    mem_biUnion.mpr ⟨s,mem_univ s,mem_image_of_mem _ hv⟩⟩⟩)

theorem floor {e : ℕ} (R : Row) (N q p : ℕ) [NeZero q] (o : Request e) :
    exp ((1/10^9:ℝ)*H N)/AuxiliaryTwentyReferences.ref R N q p≤envelope R N q p o :=
  le_max' _ _ (mem_insert_self _ _)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (height d N) B₂) (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let V := alphabet d (value R.width) N
    let y := alphabet mainD a N
    let m := AuxiliaryTwentyReferences.ref R N q p
    let b := envelope R N q p o.ask
    let F := fun Q r v x=>AuxiliaryOriginalPair.residual N (FifthSourceUnit.step Q r v).natAbs o.ask
      (radius d N q Q r v) (FifthChildPointCase.value q Q r (base.form Q r) v x)
    let Z := fun Q r s x=>∑v∈points q p y M V Q r s,F Q r v x
    let W := fun Q (t : ℕ×ZMod q)=>(q:ℝ)*mass (Q:=Q) (r:=t.1) N (base.form Q t.1) t.2
    exp ((1/10^9:ℝ)*H N)≤m*b ∧ AuxiliaryOriginalMoment.avg q M (fun Q t=>W Q t*
      finite (Q:=Q) (r:=t.1) N (base.form Q t.1) t.2 (fun x=>(Z Q t.1 t.2 x)^2))≤
      2*(D N)^(-7*B N)*(m*b)^2 := by
  filter_upwards [AuxiliaryRationalSquare.integrate rh grh row 600011 800001 (by norm_num) (by norm_num),
    AuxiliaryRationalSquare.relativeDebt,OriginalMainLocalCount.scalarPrices,AuxiliaryProxyCap.point rh row ω ω0,
    AuxiliaryNearTape.original rh grh row ω ω0,AuxiliaryOriginalPair.original rh grh row ω ω0,
    AuxiliaryFiniteTransfer.original row,AuxiliaryActualBudget.trueReference rh row,requestCaps row,scales row,
    (AuxiliaryRationalReference.alphTop mainD a constants.2.2.1 constants.2.1).eventually_gt_atTop 2,
    Dtop.eventually_ge_atTop 2,geometry,InputDegreeScale.sizeTop.eventually_gt_atTop 0] with
    N aggregate debt prices scalar nearPair farPair finiteLaw floorM caps scales large D2 geo jp
  intro n q p inst deg pp tag pc cond req rough B₂ mon irr bd base o M V y m b F Z W
  have qp := NeZero.pos q
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qY := (caps q p qp pp req).2.1
  have mp : 0<m := (exp_pos _).trans_le (floorM q p pp cond req)
  have bp : 0<b := (div_pos (exp_pos _) mp).trans_le (floor R N q p o.ask)
  have room : exp ((1/10^9:ℝ)*H N)≤m*b := by
    rw [mul_comm m]
    exact (div_le_iff₀ mp).mp (floor R N q p o.ask)
  let P := fun Q r s=>points q p y M V Q r s
  let A := fun Q r v x=>(test o.ask).read (FifthChildPointCase.value q Q r (base.form Q r) v x)
  let Dp := (D N)^(600011:ℝ)
  let η := (D N)^(-8*B N+800001)+(D N)^(-8*B N)
  have D0 := zero_le_one.trans geo.1
  have dp0 : 0≤Dp := rpow_nonneg D0 _
  have η0 : 0≤η := add_nonneg (rpow_nonneg D0 _) (rpow_nonneg D0 _)
  have powStep : 2*(D N)^(600010:ℝ)≤Dp := by
    have h := mul_le_mul_of_nonneg_right D2 (rpow_nonneg D0 (600010:ℝ))
    refine h.trans_eq ?_
    nth_rw 1 [←rpow_one (D N)]
    rw [←rpow_add (zero_lt_one.trans_le geo.1)]
    norm_num [Dp]
  have a300 : (D N)^(300010:ℝ)+(D N)^(17000:ℝ)≤Dp := by
    linarith only [powStep,rpow_le_rpow_of_exponent_le geo.1 (show (17000:ℝ)≤600010 by norm_num),
      rpow_le_rpow_of_exponent_le geo.1 (show (300010:ℝ)≤600010 by norm_num)]
  have a600 : (D N)^(600010:ℝ)+((D N)^(17000:ℝ))^2≤Dp := by
    have u : ((D N)^(17000:ℝ))^2≤(D N)^(600010:ℝ) := by
      rw [pow_two,←rpow_add (zero_lt_one.trans_le geo.1)]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [u,powStep]
  refine ⟨room,(le_trans ?_ (debt (m*b) room))⟩
  apply aggregate q p pp pc cond req b _ W bp.le
  intro Q hQ t ht
  let r := t.1
  let s := t.2
  have hr : r∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
  have ad : q=1 ∨ admissible q Q r s := by
    rcases cond with eq|⟨pr,_⟩
    · exact Or.inl eq
    · letI : Fact q.Prime := ⟨pr⟩
      exact Or.inr (sub_ne_zero.mp (isUnit_iff_ne_zero.mp (mem_filter.mp ht).2))
  have mask := finiteLaw n q Q r deg qY (cond.imp_right (fun z=>⟨z.1,large.trans_le z.2⟩))
    (base.form Q r) s ad (fun _=>0) (by simp)
  have massp : 0<mass (Q:=Q) (r:=r) N (base.form Q r) s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) qr)).trans_le mask.1
  refine ⟨mul_nonneg qr.le massp.le,mask.2.1,?_⟩
  obtain ⟨anchor,digits,bits,eval,poly⟩ := base.valid Q hQ r hr
  have target := AuxiliarySquareExpansion.withProxy (Q:=Q) (r:=r) jp (base.form Q r) s massp (P Q r s) (F Q r) (A Q r)
    (u:=(D N)^(17000:ℝ)*b) (a:=Dp*b) (b:=Dp*b^2) (c:=η*b^2)
    (k:=(D N)^(300010:ℝ)*b) (l:=(D N)^(600010:ℝ)*b^2)
    (mul_nonneg (rpow_nonneg D0 _) bp.le) (mul_nonneg dp0 bp.le)
    (mul_nonneg dp0 (sq_nonneg b)) (mul_nonneg η0 (sq_nonneg b))
    (by rw [←add_mul];exact mul_le_mul_of_nonneg_right a300 bp.le)
    (by rw [mul_pow,←add_mul];exact mul_le_mul_of_nonneg_right a600 (sq_nonneg b))
  apply target
  · intro v hv x
    let h := (FifthSourceUnit.step Q r v).natAbs
    have vv : PointData q (max y p) M V Q r s v := by
      with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
    have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
    have hU := stepBound vv
    have hN := hU.trans scales.2.2.2.2.2.2.2
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
    have r := scalar q h v.2 ((v.1:ℝ)/v.2) o qp qY hp (AuxiliaryOriginalPair.stepLower vv) hU bL
      (denominatorLe vv.denominator) t0 (t1.trans (by norm_num)) (FifthChildPointCase.value q Q r (base.form Q r) v x)
    have dv0 : 0≤density N q Q t.1 o.ask v := refNonneg _ _ _
    have bound' := (mul_le_mul_of_nonneg_right (prices.2.2 h hN) dv0).trans
      (mul_le_mul_of_nonneg_left (bound R N q p o.ask s hQ hr hv) (rpow_nonneg D0 _))
    exact ⟨r.1,((test o.ask).unit _).1,r.2.1,r.2.2.trans bound'⟩
  · intro v hv w hw ne
    have z := nearPair n q p Q r (base.c Q r) (base.e Q r) deg pp tag cond req hQ hr rough
      (deg ▸ anchor) (deg ▸ digits) bits eval (by rw [poly];exact irr) (by rw [poly];exact mon) (by rw [poly];exact bd) s ad v hv w hw ne o o
    have v0 : 0≤density N q Q r o.ask v := refNonneg _ _ _
    have w0 : 0≤density N q Q r o.ask w := refNonneg _ _ _
    have vb := bound R N q p o.ask s hQ hr hv
    have wb := bound R N q p o.ask s hQ hr hw
    have a := mul_le_mul prices.1 (mul_le_mul vb wb w0 bp.le) (mul_nonneg v0 w0) (rpow_nonneg D0 _)
    have b₁ := mul_le_mul prices.2.1 vb v0 (rpow_nonneg D0 _)
    exact ⟨(le_abs_self _).trans (z.2.2.2.2.1.trans (by simpa only [density,b,pow_two,mul_assoc] using a)),
      (le_abs_self _).trans (z.2.2.2.2.2.trans b₁)⟩
  · intro v hv w hw ne gap
    have z := farPair n q p Q r (base.c Q r) (base.e Q r) deg pp tag cond req hQ hr rough
      (deg ▸ anchor) (deg ▸ digits) bits eval (by rw [poly];exact irr) (by rw [poly];exact mon) (by rw [poly];exact bd) s ad v hv w hw ne gap o o
    have w0 : 0≤density N q Q r o.ask w := refNonneg _ _ _
    have a := mul_le_mul (bound R N q p o.ask s hQ hr hv) (bound R N q p o.ask s hQ hr hw) w0 bp.le
    exact (le_abs_self _).trans (z.2.2.2.2.2.trans (by
      rw [mul_comm η]
      simpa only [density,b,η,pow_two] using (mul_le_mul_of_nonneg_right a η0)))

end AuxiliaryLocalCount
#print axioms AuxiliaryLocalCount.original
