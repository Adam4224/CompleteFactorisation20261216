module

public import MainRoutedRational
public import MainRoutedMarked
public import FifthChildSlopeGrid
public import MainInternalRationalCells

@[expose] public section

/-! Astra 6.2. Pooled tagged rational cells on the same original
field and root labels, with one large-sieve square after pooling. -/
noncomputable section
namespace MainRoutedPooledCells
open Filter Finset Real FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open MainRoutedSchedule MainRoutedRational
open RationalSampling RationalGridEnergy SmoothDenominatorMarginal
open RationalPointInverse (raw)
open PhysicalRationalHistogram OriginalRational
open FifthChildRationalGrid (vkey bkey label pairPoint labelExact)
open scoped Topology Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

abbrev cofactors (q y j M V p i : ℕ) :=
  cell (tagNumerators q y M V p) (numeratorBin j M V p) i

abbrev numCell (q y j M V P i : ℕ) :=
  cell (pooledNumerators q y M V P) (vkey j M V) i

abbrev denCell (j V k : ℕ) :=
  cell (childDenominators V) (bkey j V) k

theorem tagsIntoCell {q y j M V P p i : ℕ} (hp : p∈sourcePrimes P) :
    (cofactors q y j M V p i).image (fun a => p*a)⊆numCell q y j M V P i := by
  intro a ha
  obtain ⟨v,hv,eq⟩ := mem_image.mp ha
  obtain ⟨h,e⟩ := mem_filter.mp hv
  subst a
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨v,h,rfl⟩⟩,by simpa only [vkey,numeratorBin,one_mul] using e⟩

theorem numCell_eq {q y j M V P i : ℕ} :
    numCell q y j M V P i=(sourcePrimes P).biUnion
      (fun p => (cofactors q y j M V p i).image (fun a => p*a)) := by
  ext a
  constructor
  · intro h
    obtain ⟨ha,hi⟩ := mem_filter.mp h
    obtain ⟨p,hp,ap⟩ := mem_biUnion.mp ha
    obtain ⟨v,hv,eq⟩ := mem_image.mp ap
    subst a
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,by simpa only [vkey,numeratorBin,one_mul] using hi⟩,rfl⟩⟩
  · intro h
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp h
    exact tagsIntoCell hp hm

theorem cofactorsDisjoint {q y j M V P i : ℕ} (yp : y≤P) :
    (sourcePrimes P : Set ℕ).PairwiseDisjoint
      (fun p => (cofactors q y j M V p i).image (fun a => p*a)) := by
  intro p hp t ht ne
  apply (taggedDisjoint (q:=q) (M:=M) (V:=V) yp hp ht ne).mono
  · exact image_subset_image (filter_subset _ _)
  · exact image_subset_image (filter_subset _ _)

theorem numCell_card {q y j M V P i : ℕ} (yp : y≤P) :
    (numCell q y j M V P i).card=∑p∈sourcePrimes P,(cofactors q y j M V p i).card := by
  rw [numCell_eq,card_biUnion (cofactorsDisjoint yp)]
  apply sum_congr rfl
  intro p hp
  exact card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (sourcePrimeData hp).1.pos eq)

theorem cofactorInterval {q y j M V p i : ℕ} :
    ∃l x : ℕ,l≤x ∧ x≤(M*V)/(8*p) ∧
      cofactors q y j M V p i=numerators q y l x := by
  let S := cofactors q y j M V p i
  by_cases nonempty : S.Nonempty
  · let a := S.min' nonempty
    let b := S.max' nonempty
    have ha := min'_mem S nonempty
    have hb := max'_mem S nonempty
    have amin (k : ℕ) (hk : k∈S) : a≤k := min'_le S k hk
    have bmax (k : ℕ) (hk : k∈S) : k≤b := le_max' S k hk
    obtain ⟨hat,ahi⟩ := mem_filter.mp ha
    obtain ⟨hbt,bhi⟩ := mem_filter.mp hb
    have alo := (mem_Ioc.mp (mem_filter.mp hat).1).1
    have apos : 0<a := (Nat.zero_le _).trans_lt alo
    have btop := (mem_Ioc.mp (mem_filter.mp hbt).1).2
    refine ⟨a-1,b,(Nat.sub_le _ _).trans (amin b hb),btop,?_⟩
    change S=_
    ext k
    constructor
    · intro hk
      obtain ⟨ht,_⟩ := mem_filter.mp hk
      obtain ⟨_,hs,hq⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,bmax k hk⟩,hs,hq⟩
      have := amin k hk
      omega
    · intro hk
      obtain ⟨hk,hs,hq⟩ := mem_filter.mp hk
      have kal : a≤k := by
        have := (mem_Ioc.mp hk).1
        omega
      have kbu : k≤b := (mem_Ioc.mp hk).2
      have low : numeratorBin j M V p a≤numeratorBin j M V p k :=
        Nat.div_le_div_right (Nat.mul_le_mul_left j (Nat.mul_le_mul_left p kal))
      have high : numeratorBin j M V p k≤numeratorBin j M V p b :=
        Nat.div_le_div_right (Nat.mul_le_mul_left j (Nat.mul_le_mul_left p kbu))
      rw [show numeratorBin j M V p a=i from ahi] at low
      rw [show numeratorBin j M V p b=i from bhi] at high
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨alo.trans_le kal,kbu.trans btop⟩,hs,hq⟩,le_antisymm high low⟩
  · refine ⟨0,0,le_rfl,Nat.zero_le _,?_⟩
    change S=_
    rw [show S=∅ from not_nonempty_iff_eq_empty.mp nonempty]
    simp [numerators]

theorem imageMarginal {Q q p : ℕ} [NeZero Q] [Fact q.Prime] (pp : p.Prime)
    (qp : q<p) (A B : Finset ℕ) (unitA : ∀a∈A,a.Coprime q)
    (s : (ZMod Q)ˣ×(ZMod q)ˣ) :
    marginal Q q (A.image (fun a => p*a)) B s=marginal Q q A B (s.1,s.2/unit q p) := by
  have pc := (primeCoprime Fact.out pp qp).symm
  simp only [asMarginal,DenominatorOrthogonality.count]
  congr 1
  rw [sum_image (fun v _ w _ eq => Nat.eq_of_mul_eq_mul_left pp.pos eq)]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro b _
  have kc := unitA k hk
  have mul : unit q (p*k)=unit q p*unit q k := by
    apply Units.ext
    rw [unitVal (Nat.coprime_mul_iff_left.mpr ⟨pc,kc⟩),Units.val_mul,unitVal pc,unitVal kc,Nat.cast_mul]
  have cancel : (s.2/unit q p*unit q b)*unit q p=s.2*unit q b := by
    calc
      _ = (s.2/unit q p*unit q p)*unit q b := by ac_rfl
      _ = _ := by rw [div_mul_cancel]
  have phase : unit q (p*k)=s.2*unit q b ↔ unit q k=s.2/unit q p*unit q b := by
    rw [mul]
    constructor
    · intro h
      apply mul_right_cancel (b:=unit q p)
      rw [cancel,mul_comm]
      exact h
    · intro h
      rw [mul_comm,h,cancel]
  by_cases h : unit q (p*k)=s.2*unit q b
  · simp only [if_pos h,if_pos (phase.mp h)]
  · simp only [if_neg h,if_neg (mt phase.mpr h)]

theorem cellMarginal {Q q y j M V P i k : ℕ} [NeZero Q] [Fact q.Prime] (yp : y≤P) (qp : q≤P)
    (s : (ZMod Q)ˣ×(ZMod q)ˣ) :
    marginal Q q (numCell q y j M V P i) (denCell j V k) s=
      ∑p∈sourcePrimes P,marginal Q q (cofactors q y j M V p i) (denCell j V k) (s.1,s.2/unit q p) := by
  calc
    _ = ∑p∈sourcePrimes P,marginal Q q ((cofactors q y j M V p i).image (fun a => p*a)) (denCell j V k) s := by
      rw [numCell_eq]
      simp only [asMarginal,DenominatorOrthogonality.count,←sum_div,sum_biUnion (cofactorsDisjoint yp)]
    _ = _ := sum_congr rfl (fun p hp => imageMarginal (sourcePrimeData hp).1
      (qp.trans_lt (sourcePrimeData hp).2.1) _ _ (fun a ha => (mem_filter.mp (mem_filter.mp ha).1).2.2) s)

theorem cellReference {Q q y j M V P i k : ℕ} (yp : y≤P) :
    OriginalSmoothRationalGrid.reference Q q (numCell q y j M V P i) (denCell j V k)=
      ∑p∈sourcePrimes P,OriginalSmoothRationalGrid.reference Q q
        (cofactors q y j M V p i) (denCell j V k) := by
  simp only [OriginalSmoothRationalGrid.reference,numCell_card yp,Nat.cast_sum,sum_mul,sum_div]

theorem cellPrincipal (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(Q q y j M V P i k : ℕ) [NeZero Q] [Fact q.Prime], y≤P → q≤P → q≤V/2 →
    ∀s : (ZMod Q)ˣ×(ZMod q)ˣ,
    |marginal Q q (numCell q y j M V P i) (denCell j V k) s-
      OriginalSmoothRationalGrid.reference Q q (numCell q y j M V P i) (denCell j V k)|≤
        sourceAllowance C q M V P Q := by
  obtain ⟨C,cz,base⟩ := SmoothDenominatorMarginal.fromGRH grh
  refine ⟨C,cz,?_⟩
  intro Q q y j M V P i k _ qq yp qp qv s
  let B := denCell j V k
  have sub : B⊆childDenominators V := filter_subset _ _
  have strip : B⊆Ico 0 (0+(V+1)) := by
    intro b hb
    exact mem_Ico.mpr ⟨Nat.zero_le _,by
      simpa only [zero_add,Nat.lt_succ_iff] using denominatorLe (sub hb)⟩
  have cop (b : ℕ) (hb : b∈B) : b.Coprime q :=
    (primeCoprime qq.out (denominatorData (sub hb)).1 (qv.trans_lt (denominatorData (sub hb)).2.1)).symm
  have one (p : ℕ) (_ : p∈sourcePrimes P) :
      |marginal Q q (cofactors q y j M V p i) B (s.1,s.2/unit q p)-
        OriginalSmoothRationalGrid.reference Q q (cofactors q y j M V p i) B|≤
          OriginalSmoothRationalGrid.allowance C Q q ((M*V)/(8*p)) (V+1) (childDenominators V) := by
    obtain ⟨l,x,lx,xupper,interval⟩ := cofactorInterval (q:=q) (y:=y) (j:=j) (M:=M) (V:=V) (p:=p) (i:=i)
    have h := base Q q y l x 0 (V+1) B (s.1,s.2/unit q p) lx strip cop
    have upper : OriginalSmoothRationalGrid.allowance C Q q x (V+1) B≤
        OriginalSmoothRationalGrid.allowance C Q q ((M*V)/(8*p)) (V+1) (childDenominators V) := by
      unfold OriginalSmoothRationalGrid.allowance
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_ (sqrt_nonneg _) (by positivity)
      · exact rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr xupper)
          (by norm_num [SmoothPrefixTransfer.loss])
      · apply sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)
    rw [interval]
    exact (show _≤OriginalSmoothRationalGrid.allowance C Q q x (V+1) B by
      simpa only [OriginalSmoothRationalGrid.reference,OriginalSmoothRationalGrid.allowance,
        ZMod.card_units_eq_totient] using h).trans upper
  rw [cellMarginal yp qp,cellReference yp,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum one)


def gridCount (q y j M V P Q r i k : ℕ) (s : ZMod q) :=
  (raw q Q r 1 V s (numCell q y j M V P i) (denCell j V k)).card

def gridResidual (q y j M V P Q i k : ℕ) [Fact q.Prime] (t : ℕ×ZMod q) :=
  (gridCount q y j M V P Q t.1 i k t.2:ℝ)-
    if hQ : Q=0 then 0 else
      letI : NeZero Q := ⟨hQ⟩
      marginal Q q (numCell q y j M V P i) (denCell j V k) (phaseUnit q M Q t)

theorem numSize {q y M V P v : ℕ} (hv : v∈pooledNumerators q y M V P) :
    0<v ∧ M*V≤16*v ∧ 8*v≤M*V := by
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  have g := tagData (sourcePrimeData hp).1.pos hk
  exact ⟨Nat.mul_pos (sourcePrimeData hp).1.pos g.1,g.2.1,g.2.2.1⟩

theorem cellsResidual {q y j M V P : ℕ} [Fact q.Prime] (jp : 0<j) (mp : 0<M) (vp : 0<V) (yp : y≤P)
    (qv : q≤V/2) (qP : q≤P) (vm : V≤3*M/4) (pm : 2*P≤3*M/4) :
    ((3*M/4:ℕ):ℝ)*
      (∑i∈range j,∑ k∈range j,∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
        (gridResidual q y j M V P Q i k t)^2)≤sourceResidualPrice q y M V P := by
  let A := pooledNumerators q y M V P
  let B := childDenominators V
  have qM : q≤3*M/4 := qP.trans (by omega)
  have vcap (Q : ℕ) (hQ : Q∈fieldPrimes M) (v : ℕ) (hv : v∈A) :
      v.Coprime Q ∧ v.Coprime q :=
    (pooledData yp qP (fieldPrimeData hQ).1 (pm.trans_lt (fieldPrimeData hQ).2.1) hv).2.2.2
  have copB (Q : ℕ) (hQ : Q∈fieldPrimes M) (b : ℕ) (hb : b∈B) :
      b.Coprime Q ∧ b.Coprime q := by
    have bprime := (denominatorData hb).1
    exact ⟨primeCoprime bprime (fieldPrimeData hQ).1
      ((denominatorLe hb).trans_lt (vm.trans_lt (fieldPrimeData hQ).2.1)),
      (primeCoprime Fact.out bprime (qv.trans_lt (denominatorData hb).2.1)).symm⟩
  have size (v : ℕ) (hv : v∈A) (b : ℕ) (hb : b∈B) : v*b≤productEnd M V := by
    have h := (numSize hv).2.2
    have hi : v≤numeratorEnd M V := by unfold numeratorEnd; omega
    exact Nat.mul_le_mul hi (denominatorLe hb)
  have aBins (v : ℕ) (hv : v∈A) : vkey j M V v ∈ range j := by
    apply mem_range.mpr
    change j*(1*v)/(M*V)<j
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos mp vp)).mpr
    rw [one_mul]
    exact Nat.mul_lt_mul_of_pos_left (by have a := numSize hv; omega) jp
  have bBins (b : ℕ) (hb : b∈B) : bkey j V b∈range j := by
    apply mem_range.mpr
    change j*b/V<j
    apply (Nat.div_lt_iff_lt_mul vp).mpr
    exact Nat.mul_lt_mul_of_pos_left (by have a := (denominatorData hb).2.2; omega) jp
  have all := sampled q M (3*M/4) (productEnd M V) mp (fieldPrimes M) (offsets M) A B
    (range j) (range j) (vkey j M V) (bkey j V) aBins bBins (fun _ hQ => (fieldPrimeData hQ).1)
    (fun _ hQ => ⟨(fieldPrimeData hQ).2.1.le,(fieldPrimeData hQ).2.2⟩)
    (fun _ hQ _ hr => offsetLt hQ hr) size (fun v hv => (numSize hv).1)
    (fun _ hb => (denominatorData hb).1) vcap copB
    (fun _ => 1) (fun _ => 1) (fun Q => fieldUnit q M Q qM) (fun _ hQ => fieldUnitVal qM hQ)
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => sum_le_sum (fun k _ =>
    sum_le_sum (fun Q hQ => ?_)))) (Nat.cast_nonneg _)) all
  letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
  let a := numCell q y j M V P i
  let b := denCell j V k
  let f := sampleCost Q q a b 1 1
  change _≤sampleSum q Q a b (offsets M) 1 1
  have nz (t : ℕ×ZMod q) : 0≤f t :=
    sum_nonneg (fun _ _ => by split <;> first | exact sq_nonneg _ | exact le_rfl)
  rw [sampleSum,dif_neg (fieldPrimeData hQ).1.ne_zero]
  refine (sum_le_sum (g:=f) (fun t ht => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (fun _ ht => (mem_filter.mp ht).1) (fun t _ _ => nz t))
  have geo (v : ℕ) (hv : v∈a) (w : ℕ) (hw : w∈b) : 1*v≤t.1*w := by
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have rm : M≤2*t.1 := by have rt := (mem_Ioc.mp hr).1; omega
    have bv : V≤2*w := by
      have bt := (denominatorData (mem_filter.mp hw).1).2.1
      omega
    have prod := Nat.mul_le_mul rm bv
    have hi := (numSize (mem_filter.mp hv).1).2.2
    nlinarith only [prod,hi,Nat.zero_le (t.1*w)]
  have sc := RationalPopulationResidual.signedCount q Q t.1 1 V t.2 a b 1 1 (phaseUnit q M Q t)
    (by decide) (primeCoprime Fact.out (fieldPrimeData hQ).1 (qM.trans_lt (fieldPrimeData hQ).2.1)).symm
    (fun _ hb => denominatorLe (mem_filter.mp hb).1) geo (by simp) (by simp)
    (fun v hv => vcap Q hQ v (mem_filter.mp hv).1) (fun w hw => copB Q hQ w (mem_filter.mp hw).1)
    (phaseUnitCode hQ t ht)
  simpa only [gridResidual,gridCount,dif_neg (fieldPrimeData hQ).1.ne_zero,f,a,b] using sc.le

theorem gridCount_eq {q y j M V P Q r i k : ℕ} (s : ZMod q) :
    gridCount q y j M V P Q r i k s=
      ((sourcePoints q y M V P Q r s).filter (fun v => label j M V Q r v=(k,i))).card := by
  unfold gridCount sourcePoints
  congr 1
  ext v
  simp only [raw,numCell,denCell,cell,mem_filter,mem_product,label,Prod.mk.injEq]
  tauto


open FifthChildSlopeGrid (close pairSet pairSetCard)
private theorem slopeDet {j V : ℕ} {v w : ℕ×ℕ}
    (bp : 0<(v.2:ℝ)) (ep : 0<(w.2:ℝ)) (bv : (v.2:ℝ)≤V) (ev : (w.2:ℝ)≤V)
    (gap : close j v w) :
    |(v.1:ℝ)*w.2-(w.1:ℝ)*v.2|≤(V:ℝ)^2/j := by
  have eq : (v.2:ℝ)*w.2*((w.1:ℝ)/w.2-(v.1:ℝ)/v.2)=(w.1:ℝ)*v.2-(v.1:ℝ)*w.2 := by
    field_simp [bp.ne',ep.ne']
  rw [abs_sub_comm,←eq,abs_mul,abs_of_nonneg (mul_nonneg bp.le ep.le)]
  have size : (v.2:ℝ)*w.2≤(V:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul bv ev ep.le (Nat.cast_nonneg V)
  exact (mul_le_mul size gap.2.le (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem physicalClose {q y j M V P' Q r : ℕ} [Fact q.Prime] (jp : 0<j) (vp : 0<V) (yp : y≤P')
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
    ((pairSet j (sourcePoints q y M V P' Q r s)).card:ℝ)≤
      13*(j:ℝ)*∑i∈range j,∑k∈range j,(gridCount q y j M V P' Q r i k s:ℝ)^2 := by
  let P := sourcePoints q y M V P' Q r s
  let key := label j M V Q r
  have mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have vp' : 0<(V:ℝ) := Nat.cast_pos.mpr vp
  have j0 : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have geom (v : ℕ×ℕ) (hv : v∈P) := FifthChildRationalGrid.boxGeometry hQ hr s hs
    (@MainRoutedMarked.sourceSubset q y M V P' Q r yp hQ hr s v hv)
  have B (v : ℕ×ℕ) (hv : v∈P) := (geom v hv).1
  have pos (v) (hv : v∈P) := ActualThinPairs.position jp (Nat.cast_pos.mpr mp) vp' (B v hv)
  have keys (v) (hv : v∈P) := @labelExact j M V Q r v (geom v hv).2
  have cover (v) (hv : v∈P) : key v∈RootGridPairs.grid j := by
    change label j M V Q r v∈RootGridPairs.grid j
    rw [←keys v hv]
    exact (pos v hv).1
  have bnds (v) (hv : v∈P) : 0<(v.2:ℝ) ∧ (v.2:ℝ)≤V := by
    obtain ⟨lo,hi,_,_,_⟩ := B v hv
    change (V:ℝ)/2≤(v.2:ℝ) at lo
    change (v.2:ℝ)≤3*(V:ℝ)/4 at hi
    constructor <;> linarith only [lo,hi,vp']
  have edges (v) (hv : v∈P) (w) (hw : w∈P) (e : w∈P.filter (close j v)) :
      RootGridPairs.near j (key v) (key w) := by
    obtain ⟨a,ha,a1,a2⟩ := (pos v hv).2
    obtain ⟨b,hb,b1,b2⟩ := (pos w hw).2
    rw [keys v hv] at ha
    rw [keys w hw] at hb
    refine ⟨a,b,ha,hb,?_⟩
    rw [a1,a2,b1,b2]
    have ⟨bv,vV⟩ := bnds v hv
    have ⟨bw,wV⟩ := bnds w hw
    have dt := slopeDet bv bw vV wV (mem_filter.mp e).2
    simpa only [ActualThinPairs.x,ActualThinPairs.y,ActualThinPairs.height,pairPoint,Int.cast_natCast] using
      GridPointCounts.determinant v.1 v.2 w.1 w.2 r Q M V j (Nat.cast_pos.mpr mp) vp'
        j0 (Nat.cast_nonneg Q) (Nat.cast_le.mpr (fieldPrimeData hQ).2.2) dt
  have bound := GridPointCounts.thin P j jp key cover (fun v => P.filter (close j v)) edges
  have exactCell (i k : ℕ) : GridPointCounts.population P key (k,i)=(gridCount q y j M V P' Q r i k s:ℝ) := by
    unfold GridPointCounts.population
    rw [gridCount_eq s]
  simp only [RootGridPairs.grid,Finset.sum_product] at bound
  rw [Finset.sum_comm] at bound
  rw [pairSetCard]
  simpa only [exactCell,Nat.cast_mul,Nat.cast_ofNat] using bound



open FifthChildRationalGrid (markedMean markedMeanSum markedMono markedAdd markedScale markedConst)

theorem markedSum {ι : Type*} (q M : ℕ) [NeZero q] (J : Finset ι)
    (F : ι→ℕ→ℕ→ZMod q→ℝ) :
    markedMean q M (fun Q r s => ∑i∈J,F i Q r s)=∑i∈J,markedMean q M (F i) := by
  simp only [markedMeanSum,←sum_div]
  apply congrArg (fun a : ℝ => a/(envSize M*(q:ℝ)))
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => Finset.sum_comm)

def paidError (q y M V P : ℕ) : ℝ :=
  sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q)

theorem normalizedCellsResidual {q y j M V P : ℕ} [Fact q.Prime] (jp : 0<j) (m32 : 32≤M)
    (vp : 0<V) (env : 0<envSize M) (yp : y≤P)
    (qv : q≤V/2) (qP : q≤P) (vm : V≤3*M/4) (pm : 2*P≤3*M/4) :
    markedMean q M (fun Q r s => ∑i∈range j,∑k∈range j,(gridResidual q y j M V P Q i k (r,s))^2)≤
      paidError q y M V P := by
  have kp : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have raw := cellsResidual jp (show 0<M by omega) vp yp qv qP vm pm
  simp_rw [markedSum,markedMeanSum,←sum_div]
  let S := ∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,
    (gridResidual q y j M V P Q i k t)^2
  change S/(envSize M*(q:ℝ))≤paidError q y M V P
  unfold paidError
  apply (le_div_iff₀ (mul_pos (mul_pos kp env) qp)).mpr
  have step : S/(envSize M*(q:ℝ))*(((3*M/4:ℕ):ℝ)*envSize M*q)=((3*M/4:ℕ):ℝ)*S := by
    field_simp [qp.ne',env.ne']
  exact step.trans_le raw

theorem cellCap {q y j M V P Q i k : ℕ} [Fact q.Prime]
    (m4 : 4≤M) (hQ : Q∈fieldPrimes M) (jp : 0<j)
    (capA : ((numCell q y j M V P i).card:ℝ)≤4096*(pooledNumerators q y M V P).card/(j:ℝ))
    (capB : ((denCell j V k).card:ℝ)≤64*(childDenominators V).card/(j:ℝ)) :
    OriginalSmoothRationalGrid.reference Q q (numCell q y j M V P i) (denCell j V k)≤
      1048576*sourceReference q y M V P/(j:ℝ)^2 := by
  have j0 : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have step := mul_le_mul capA capB (Nat.cast_nonneg _) (by positivity)
  have b := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right step (Nat.cast_nonneg q.totient)) (Nat.cast_nonneg Q.totient)
  have e (x y : ℝ) :
      ((4096*x/j)*(64*y/j)/(q.totient:ℝ))/(Q.totient:ℝ)=
        262144*((x*y/q.totient)/Q.totient)/(j:ℝ)^2 := by
    have q0 : (q.totient:ℝ)≠0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Fact.out : q.Prime).pos)).ne'
    have Q0 : (Q.totient:ℝ)≠0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)).ne'
    field_simp [j0.ne',q0,Q0]
    ring
  rw [e] at b
  exact b.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sourceReferenceCap (q:=q) (y:=y) (V:=V) (P:=P) m4 hQ)
    (by norm_num : (0:ℝ)≤262144)) (sq_nonneg (j:ℝ))).trans_eq (by ring))

/-- Integrated actual counts on the pooled grid. The large-sieve remainder is
summed before paying the arithmetic smooth-interval and prime-cell caps. -/
theorem cellsMoment {C : ℝ} {q y j M V P : ℕ} [Fact q.Prime]
    (jp : 0<j) (m32 : 32≤M) (vp : 0<V) (env : 0<envSize M) (yp : y≤P)
    (qv : q≤V/2) (qP : q≤P) (vm : V≤3*M/4) (pm : 2*P≤3*M/4)
    (principal : ∀(Q : ℕ) (hQ : Q∈fieldPrimes M) (i k : ℕ) (t : ℕ×ZMod q),
      letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
      |marginal Q q (numCell q y j M V P i) (denCell j V k) (phaseUnit q M Q t)-
        OriginalSmoothRationalGrid.reference Q q (numCell q y j M V P i) (denCell j V k)|≤
          sourceAllowance C q M V P Q)
    (allowance : ∀Q∈fieldPrimes M,sourceAllowance C q M V P Q≤sourceReference q y M V P/(j:ℝ)^2)
    (capA : ∀i∈range j,((numCell q y j M V P i).card:ℝ)≤4096*(pooledNumerators q y M V P).card/(j:ℝ))
    (capB : ∀k∈range j,((denCell j V k).card:ℝ)≤64*(childDenominators V).card/(j:ℝ)) :
    markedMean q M (fun Q r s => ∑i∈range j,∑k∈range j,(gridCount q y j M V P Q r i k s:ℝ)^2)≤
      2*(1048577:ℝ)^2*(sourceReference q y M V P)^2/(j:ℝ)^2 + 2*paidError q y M V P := by
  let m := sourceReference q y M V P
  let T := (1048577:ℝ)*m/(j:ℝ)^2
  have jp' : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have eachCell (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (s : ZMod q) (i) (hi : i∈range j) (k) (hk : k∈range j) :
      (gridCount q y j M V P Q r i k s:ℝ)^2≤2*T^2+2*(gridResidual q y j M V P Q i k (r,s))^2 := by
    letI : NeZero Q := ⟨(fieldPrimeData hQ).1.ne_zero⟩
    let Z := (gridCount q y j M V P Q r i k s:ℝ)
    let H := gridResidual q y j M V P Q i k (r,s)
    have dis := (abs_le.mp (principal Q hQ i k (r,s))).2
    have main := cellCap ((by decide : 4≤32).trans m32) hQ jp (capA i hi) (capB k hk)
    have raw := le_abs_self H
    change gridResidual q y j M V P Q i k (r,s)≤|H| at raw
    rw [gridResidual,dif_neg (fieldPrimeData hQ).1.ne_zero] at raw
    have price : Z≤T+|H| := by
      dsimp only [Z,T,m]
      have eq : (1048577:ℝ)*sourceReference q y M V P/(j:ℝ)^2=
        1048576*sourceReference q y M V P/(j:ℝ)^2+sourceReference q y M V P/(j:ℝ)^2 := by ring
      rw [eq]
      linarith only [dis,main,raw,allowance Q hQ]
    have sq := pow_le_pow_left₀ (show 0≤Z from Nat.cast_nonneg _) price 2
    nlinarith only [sq,sq_abs H,sq_nonneg (T-|H|)]
  have all := markedMono q M _ _ (fun Q hQ r _ s _ =>
    sum_le_sum (s:=range j) (fun i hi => sum_le_sum (s:=range j) (fun k hk => eachCell Q hQ r s i hi k hk)))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum] at all
  rw [markedAdd,markedScale] at all
  have constant := markedConst q M env (show 0≤(j:ℝ)*(2*T^2) by positivity)
  have debt := normalizedCellsResidual jp m32 vp env yp qv qP vm pm
  apply all.trans
  calc
    _ ≤ (j:ℝ)*((j:ℝ)*(2*T^2))+2*paidError q y M V P := by
      have d := mul_le_mul_of_nonneg_left debt (by norm_num : (0:ℝ)≤2)
      rw [←markedScale] at d
      exact add_le_add (mul_le_mul_of_nonneg_left constant (Nat.cast_nonneg j)) d
    _ = _ := by
      dsimp [T,m]
      field_simp [jp'.ne']

#print axioms MainRoutedPooledCells.cellsMoment
#print axioms MainRoutedPooledCells.physicalClose
#print axioms MainRoutedPooledCells.cellsResidual
#print axioms MainRoutedPooledCells.cofactorInterval
#print axioms MainRoutedPooledCells.cellPrincipal
end MainRoutedPooledCells
