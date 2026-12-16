module

public import LateAuxiliaryReciprocalPopulation
public import LateAuxiliaryReciprocalDensity
public import LateAuxiliaryExecutedOriginal

@[expose] public section

/-! Astra 6.2. Price the actual correctly cropped denominator average,
with reciprocal weights fixed before inspecting the field or its children. -/
noncomputable section
namespace LateAuxiliaryIncomingBudget
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryReciprocalDensity (anchor scalar)
open LateAuxiliaryOuterComparison (edge denominator)
open LateAuxiliaryProjectionReference (weightedReference)
open AuxiliaryIncomingReferenceBudget (band harmonic)
open AuxiliaryPrintedScales (alphabet)
open AuxiliaryTaggedPopulation (keptDen)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 10800000
set_option maxRecDepth 25000

def c : ℝ := exp (160*8192+1)
theorem cp : 0<c := exp_pos _

def own (j : ℕ) (R : Row) (N l p : ℕ) := reference j R N l p*scalar j R N l

def parentWeight (j : ℕ) (R : Row) (N l : ℕ) := (1:ℝ)/((l:ℝ)*own j R N l 1)
def sourceWeight (j : ℕ) (R : Row) (N p : ℕ) := (1:ℝ)/own j R N 1 p

def active (j : ℕ) (R : Row) (N : ℕ) := Ico (exponent j R N) (parentExp j R N)
def weight (j : ℕ) (R : Row) (N k : ℕ) :=
  (insert 0 ((band k).image (parentWeight j R N))).max' (insert_nonempty _ _)

theorem weightNonneg (j : ℕ) (R : Row) (N k : ℕ) : 0≤weight j R N k :=
  le_max' _ _ (mem_insert_self _ _)

theorem weightCap {j N k l : ℕ} {R : Row} (hl : l∈band k) :
    parentWeight j R N l≤weight j R N k := le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hl))

theorem edges {j N k : ℕ} {R : Row} (hk : k∈active j R N) :
    2^exponent j R N≤2^k ∧ 2*2^k≤2^parentExp j R N := by
  exact ⟨Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).1,
    by rw [mul_comm,←pow_succ];exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).2⟩

def mode (j : ℕ) (R : Row) (N k : ℕ) : Mode (parentExp j R N) (exponent j R N) 1 zero_lt_one :=
  if h:k∈active j R N then .octave _ (fun _=>1) (edges h).1 (edges h).2 (fun _ _=>⟨le_rfl,le_rfl⟩)
  else .ordinary

private def denSite {j N b : ℕ} {R : Row} (M0 : 0<fieldHeight j N)
    (B : b∈childDenominators (widthAt j R N)) : BoxSite j R N :=
  let V := widthAt j R N
  let M := fieldHeight j N
  ⟨M*V,b,0,Nat.mul_pos M0 (Nat.pow_pos (by decide)),
    (div_le_self (by positivity : 0≤(M:ℝ)*V) (by norm_num : (1:ℝ)≤8)).trans_eq (Nat.cast_mul _ _).symm,
    le_rfl,by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast (show V≤b*2 from by have x := (denominatorData B).2.1;omega),
    denominatorLe B,le_rfl,zero_le_one⟩

private theorem upperRef {j N q p : ℕ} {R : Row} (pr : q.Prime) (Mp : 0<fieldHeight j N) (d : ℝ) (d0 : 0≤d)
    (o : Request (exponent j R N))
    (h : ∀b∈keptDen (widthAt j R N) q p,denominator j R N q b o≤d) :
    weightedReference q p o≤2*(reference j R N q p)*d := by
  let V:=widthAt j R N
  let M:=fieldHeight j N
  let y:=baseCut j N
  let U:=((tagNumerators q y M V p).card:ℝ)
  let B:=keptDen V q p
  have H := sum_le_sum (s:=B) h
  simp only [sum_const,nsmul_eq_mul] at H
  have mP : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have m0 : 0≤(M:ℝ) := mP.le
  have tot : (q:ℝ)≤2*q.totient := by
    rw [Nat.totient_prime pr]
    exact_mod_cast (show q≤2*(q-1) by have := pr.two_le;omega)
  change U*(∑b∈B,denominator j R N q b o)/((q.totient:ℝ)*M)≤
    2*(U*B.card/((q:ℝ)*M))*d
  calc
    _ ≤ U*((B.card:ℝ)*d)/((q.totient:ℝ)*M) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) m0)
    _ = (2*U*((B.card:ℝ)*d))/((2*(q.totient:ℝ))*M) := by ring
    _ ≤ (2*U*((B.card:ℝ)*d))/((q:ℝ)*M) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (Nat.cast_pos.mpr pr.pos) mP)
        (mul_le_mul_of_nonneg_right tot m0)
    _ = _ := by ring

theorem price (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j) :
    ∀ᶠ N : ℕ in atTop,∀(q : ℕ) [Fact q.Prime],baseCut j N≤q → q≤childAt j R N →
      (R.source=false → ∀k∈active j R N,
        weight j R N k*weightedReference q 1 (mode j R N k).ask≤8*c*(D N)^(132:ℝ)/(q:ℝ)) ∧
      (R.source=true → ∀p : ℕ,0<p → p≤parentAt j R N →
        0<own j R N 1 p ∧
        sourceWeight j R N p*weightedReference q p (.ordinary (e:=exponent j R N))≤8*c*(D N)^(132:ℝ)/(q:ℝ)) := by
  have dp := (scalePos late R).2.1
  filter_upwards [LateAuxiliaryReciprocalDensity.divided rh late row,
    LateAuxiliaryReciprocalPopulation.actual rh late row,
    LateAuxiliaryOuterComparison.boundedParent rh late row,LateAuxiliaryDensity.rational rh late row 1 zero_lt_one,
    LateAuxiliaryWindow.atBox rh late row 0 1 zero_lt_one,LateAuxiliaryWindow.scales late row,
    LateAuxiliaryExecutedSchedule.widths late, (AuxiliaryFieldGeometry.heightTop (du j) dp).eventually_gt_atTop 0,
    geometry] with N divided cross comp floor scalarFloor scales fits Mp geo
  intro q inst _ql qu
  let C:=c
  let A:=(D N)^(132:ℝ)
  let M:=fieldHeight j N
  let V:=widthAt j R N
  let w := AuxiliaryNativeWeights.site M V Mp (Nat.pow_pos (by decide))
  have C0 : 0≤C := cp.le
  have A0 : 0≤A := rpow_nonneg (zero_le_one.trans geo.1) _
  have qp : q.Prime := Fact.out
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have K := (fits R row)
  have ph : parentAt j R N≤alphabet mainD 2048 N := scales.2.2.2.2.1
  have qcap : q≤alphabet mainD 2048 N := qu.trans (K.2.2.2.2.le.trans ph)
  have cOne : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
  have scalarp (l : ℕ) (lp : 0<l) (lc : l≤parentAt j R N) : 0<scalar j R N l := by
    have a := scalarFloor l 1 lp (lc.trans ph) (by decide) cOne w (anchor j R N l)
      (by rw [rpow_zero,mul_one];exact div_le_self (LateAuxiliaryReciprocalDensity.anchorNonneg j R N l) (by norm_num)) le_rfl
    exact (exp_pos _).trans_le a.2.2.2.2
  have denCompare (b : ℕ) (B : b∈childDenominators V) (p l : ℕ)
      (pp : 0<p) (pc : p≤parentAt j R N) (lp : 0<l) (lc : l≤parentAt j R N)
      (a : p≤2*l) (b' : l≤2*p) :
      FixedContentBand.dens (exponent j R N) ⌊edge j R N q b⌋₊ p≤C*(A*scalar j R N l) := by
    let v := denSite Mp B
    have g := comp q p p w v qp.pos qcap pp (pc.trans ph) pp (pc.trans ph) (by omega) (by omega)
    exact g.trans (mul_le_mul_of_nonneg_left (divided q p l qp.pos qu pp pc lp lc a b') C0)
  have join (p l : ℕ) (pp : 0<p) (pc : p≤alphabet mainD 2048 N)
      (lp : 0<l) (lc : l≤parentAt j R N) (lkind : l=1 ∨ l.Prime ∧ baseCut j N≤l)
      (req : requests j R N l p)
      (o : Request (exponent j R N))
      (hat : ∀b∈keptDen V q p,denominator j R N q b o≤C*(A*scalar j R N l)) :
      0<own j R N l p ∧
      (1/((l:ℝ)*own j R N l p))*weightedReference q p o≤8*C*A/(q:ℝ) := by
    let d := scalar j R N l
    let m := reference j R N q p
    let z := reference j R N l p
    have zp : 0<z := (exp_pos _).trans_le (floor l p pp lkind req)
    have dp : 0<d := scalarp l lp lc
    have tp : 0<own j R N l p := mul_pos zp dp
    have lR : 0<(l:ℝ) := Nat.cast_pos.mpr lp
    have raw := upperRef qp Mp (C*(A*d)) (mul_nonneg C0 (mul_nonneg A0 dp.le)) o hat
    have population := cross q l p qp.pos pp pc lkind
    refine ⟨tp,(le_div_iff₀ qR).mpr ?_⟩
    calc
      _ = ((q:ℝ)*weightedReference q p o)/((l:ℝ)*own j R N l p) := by ring
      _ ≤ (2*((q:ℝ)*m)*(C*(A*d)))/((l:ℝ)*own j R N l p) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg lR.le tp.le)
        exact (mul_le_mul_of_nonneg_left raw qR.le).trans_eq (by ring)
      _ ≤ (2*(4*(l:ℝ)*z)*(C*(A*d)))/((l:ℝ)*own j R N l p) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left population (by norm_num))
          (mul_nonneg C0 (mul_nonneg A0 dp.le))) (mul_nonneg lR.le tp.le)
      _ = _ := by
        change _/((l:ℝ)*(z*d))=_
        field_simp [lR.ne',zp.ne',dp.ne'] <;> ring
  constructor
  · intro internal k hk
    let P:=2^k
    let o:=mode j R N k
    have bandEdges := edges hk
    have hi (l : ℕ) (hl : l∈band k) :
        l.Prime ∧ baseCut j N≤l ∧ l≤parentAt j R N := by
      obtain ⟨lv,lp⟩:=mem_filter.mp hl
      obtain ⟨lo,hi⟩:=mem_Ioc.mp lv
      have enc := LateAuxiliaryWindow.alphabetEq j R N
      have rl := K.2.2.2.1.trans (enc ▸ bandEdges.1)
      exact ⟨lp,rl.trans lo.le,hi.trans bandEdges.2⟩
    have priceAt (l : ℕ) (hl : l∈band k) :
        parentWeight j R N l*weightedReference q 1 o.ask≤8*C*A/(q:ℝ) := by
      obtain ⟨lp,l0,lcap⟩:=hi l hl
      have req : requests j R N l 1 := by simp only [requests,internal,Bool.false_eq_true,if_false,true_and];exact lcap
      have dz : 0≤C*(A*scalar j R N l) := mul_nonneg C0 (mul_nonneg A0 (scalarp l lp.pos lcap).le)
      have bnd (b : ℕ) (bm : b∈keptDen V q 1) :
          denominator j R N q b o.ask≤C*(A*scalar j R N l) := by
        have bc := mem_of_mem_erase (mem_of_mem_erase bm)
        have pt (p : ℕ) (pm : p∈band k) : FixedContentBand.dens (exponent j R N) ⌊edge j R N q b⌋₊ p/p≤
            (C*(A*scalar j R N l))/(p:ℝ) := by
          have pi := hi p pm
          have piv := mem_Ioc.mp (mem_filter.mp pm).1
          have liv := mem_Ioc.mp (mem_filter.mp hl).1
          exact div_le_div_of_nonneg_right (denCompare b bc p l pi.1.pos pi.2.2 lp.pos lcap
            (piv.2.trans (Nat.mul_le_mul_left _ liv.1.le)) (liv.2.trans (Nat.mul_le_mul_left _ piv.1.le))) (Nat.cast_nonneg _)
        dsimp only [o]
        rw [mode,dif_pos hk]
        change (∑p∈CompleteBandMoment.allowed P 1,1*FixedContentBand.dens (exponent j R N) ⌊edge j R N q b⌋₊ p/p)≤_
        simp only [one_mul]
        calc
          _ ≤ ∑p∈band k,FixedContentBand.dens (exponent j R N) ⌊edge j R N q b⌋₊ p/p :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>
              div_nonneg (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
          _ ≤ ∑p∈band k,(C*(A*scalar j R N l))/(p:ℝ) := sum_le_sum pt
          _ = (C*(A*scalar j R N l))*(∑p∈band k,1/(p:ℝ)) := by simp only [mul_sum,mul_one_div]
          _ ≤ _ := mul_le_of_le_one_right dz (harmonic k)
      exact (join 1 l (by decide) cOne lp.pos lcap (Or.inr ⟨lp,l0⟩) req o.ask bnd).2
    have mem := max'_mem (insert 0 ((band k).image (parentWeight j R N))) (insert_nonempty _ _)
    change weight j R N k∈insert 0 ((band k).image (parentWeight j R N)) at mem
    rcases mem_insert.mp mem with eq | hv
    · rw [eq,zero_mul]
      positivity
    · obtain ⟨l,hl,eq⟩:=mem_image.mp hv
      rw [←eq]
      exact priceAt l hl
  · intro source p pp pc
    have R1 : 1≤parentAt j R N := Nat.pow_pos (by decide)
    have req : requests j R N 1 p := by
      simp only [requests,source,if_true]
      exact ⟨pc,LateAuxiliaryWindow.alphabetEq j R N ▸ (Nat.pow_pos (by decide : 0<(2:ℕ)))⟩
    let o:Request (exponent j R N):=.ordinary
    have priceAt (b : ℕ) (bm : b∈keptDen V q p) :
        denominator j R N q b o≤C*(A*scalar j R N 1) :=
      denCompare b (mem_of_mem_erase (mem_of_mem_erase bm)) 1 1 (by decide) R1 (by decide) R1 (by decide) (by decide)
    simpa only [sourceWeight,Nat.cast_one,one_mul] using
      join p 1 pp (pc.trans ph) (by decide) R1 (Or.inl rfl) req o priceAt

end LateAuxiliaryIncomingBudget
set_option linter.hashCommand false in
#print axioms LateAuxiliaryIncomingBudget.price
