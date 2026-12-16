module

public import AuxiliarySearchCalibration
public import AuxiliaryCrossModulusPopulation

@[expose] public section

/-! Astra 6.2. Reciprocal weights for actual complete auxiliary octaves
and the fixed tagged source, priced at the incoming child modulus. -/
noncomputable section
namespace AuxiliaryIncomingReferenceBudget
open Filter Real Finset IntegerInputScales FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales
open OriginalMainCalibration PhysicalPointTest
open AuxiliaryNativeWeights (anchor reference own)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5300000
set_option maxRecDepth 12000

abbrev parentCoefficient (R : Row) (N l : ℕ) := (1:ℝ)/((l:ℝ)*own R N l 1)
abbrev sourceCoefficient (R : Row) (N p : ℕ) := (1:ℝ)/own R N 1 p
abbrev band (k : ℕ) := CompleteBandMoment.band (2^k)
def active (R : Row) (N : ℕ) := Ico (exponent R N) (parentExp R N)
def coefficient (R : Row) (N k : ℕ) :=
  (insert 0 ((band k).image (parentCoefficient R N))).max' (insert_nonempty _ _)

theorem coefficientNonneg (R : Row) (N k : ℕ) : 0≤coefficient R N k :=
  le_max' _ _ (mem_insert_self _ _)

theorem coefficientCap {R : Row} {N k l : ℕ} (hl : l∈band k) :
    parentCoefficient R N l≤coefficient R N k :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hl))

theorem bandEdges {R : Row} {N k : ℕ} (hk : k∈active R N) :
    2^exponent R N≤2^k ∧ 2*2^k≤2^parentExp R N := by
  exact ⟨Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).1,by
    rw [mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).2⟩

def mode (R : Row) (N k : ℕ) : Mode (parentExp R N) (exponent R N) 1 zero_lt_one :=
  if h:k∈active R N then .octave (2^k) (fun _=>1) (bandEdges h).1 (bandEdges h).2
    (fun _ _=>⟨le_rfl,le_rfl⟩) else .ordinary

theorem harmonic (k : ℕ) : (∑l∈band k,1/(l:ℝ))≤1 := by
  let P : ℕ := 2^k
  have Pp : 0<(P:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pbound (p : ℕ) (hp : p∈band k) : P<p ∧ p≤2*P :=
    mem_Ioc.mp (mem_filter.mp hp).1
  have hcard : (band k).card≤P := by
    change ((Ioc P (2*P)).filter Nat.Prime).card≤P
    have size (j : ℕ) : 2*j-j=j := by simp [two_mul]
    exact (card_filter_le _ _).trans ((Nat.card_Ioc P (2*P)).trans_le (size P).le)
  calc
    _ ≤ ∑ _p∈band k,1/(P:ℝ) := sum_le_sum (fun p hp =>
      div_le_div_of_nonneg_left zero_le_one Pp (Nat.cast_le.mpr (pbound p hp).1.le))
    _ = ((band k).card:ℝ)/P := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := (div_le_one Pp).mpr (Nat.cast_le.mpr hcard)

theorem rowCuts {R : Row} (row : R∈table) : ∀ᶠ N : ℕ in atTop,
    alphabet mainD a N≤childCap R N ∧ childCap R N≤parentCap R N := by
  have child : OneNorm.Auxiliary.base≤R.child := by
    have all : table.all (fun r=>decide (OneNorm.Auxiliary.base≤r.child))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all R row)
  have pc := realRow row
  have upper := AuxiliaryTwentyReferences.compare (posDegree R).1 pc.2.1 (posDegree R).2 pc.2.2.1 pc.2.2.2.2.1
  have lower : ∀ᶠ N : ℕ in atTop,alphabet mainD a N≤childCap R N := by
    by_cases eq : R.child=OneNorm.Auxiliary.base
    · filter_upwards [] with N
      simp only [childCap,childD,if_pos eq,eq]
      rfl
    · exact AuxiliaryTwentyReferences.compare constants.2.2.1 constants.2.1 (posDegree R).1 pc.2.1 (by
        have n := lt_of_le_of_ne child (Ne.symm eq)
        have u : (OneNorm.Auxiliary.base:ℝ)<(R.child:ℝ) := Nat.cast_lt.mpr n
        have v : 0<(OneNorm.Auxiliary.scale:ℝ) := by norm_num [OneNorm.Auxiliary.scale]
        change (↑(units OneNorm.Auxiliary.base):ℝ)<↑(units R.child)
        unfold units
        push_cast
        exact div_lt_div_of_pos_right u v)
  filter_upwards [lower,upper] with N l u
  exact ⟨l,u⟩

theorem price (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(q : ℕ) [Fact q.Prime],
    alphabet mainD a N≤q → q≤childCap R N →
    let K := (D N)^(132:ℝ)
    let C := AuxiliaryOuterBand.factor 1
    (R.source=false → ∀k∈active R N,
      coefficient R N k*(AuxiliaryTwentyReferences.ref R N q 1*
        AuxiliaryLocalCount.envelope R N q 1 (mode R N k).ask)≤4*C*K/(q:ℝ)) ∧
    (R.source=true → ∀p : ℕ,0<p → p≤parentCap R N →
      0<own R N 1 p ∧
      sourceCoefficient R N p*(AuxiliaryTwentyReferences.ref R N q p*
        AuxiliaryLocalCount.envelope R N q p (.ordinary (e:=exponent R N)))≤4*C*K/(q:ℝ)) := by
  filter_upwards [AuxiliarySearchCalibration.anchorEnvelope rh grh row 1 zero_lt_one,
    AuxiliaryNativeWeights.dividedRatio rh row,AuxiliaryCrossModulusPopulation.actual rh row,
    AuxiliaryActualBudget.trueReference rh row,AuxiliarySignedScales.scales row,rowCuts row,geometry] with
    N anchorLaw divided ratio floor scales cuts geo
  intro q inst qlo qhi K C
  have pr : q.Prime := Fact.out
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have Dp := zero_lt_one.trans_le geo.1
  have K0 : 0≤K := rpow_nonneg Dp.le _
  have C0 : 0≤C := (exp_pos _).le.trans (le_max_left _ _)
  have cond : q=1 ∨ q.Prime ∧ alphabet mainD a N≤q := Or.inr ⟨pr,qlo⟩
  have oneCap : 1≤parentCap R N := Nat.pow_pos (by decide)
  have pcap := scales.2.2.2.2.1
  have upper (p l : ℕ) (pl : 0<l) (lcond : l=1 ∨ l.Prime ∧ alphabet mainD a N≤l)
      (req : requests R N q p) (req' : requests R N l p) (pp : 0<p)
      (pq : p≤alphabet mainD 2048 N)
      (o : Mode (parentExp R N) (exponent R N) 1 zero_lt_one)
      (bnd : ref o.ask ⌊anchor R N q⌋₊ (height d N*alphabet d (value R.width) N)≤K*reference R N l) :
      0<own R N l p ∧ (1/((l:ℝ)*own R N l p))*(AuxiliaryTwentyReferences.ref R N q p*
        AuxiliaryLocalCount.envelope R N q p o.ask)≤4*C*K/(q:ℝ) := by
    letI : NeZero l := ⟨pl.ne'⟩
    let m := AuxiliaryTwentyReferences.ref R N q p
    let z := AuxiliaryTwentyReferences.ref R N l p
    let b := AuxiliaryLocalCount.envelope R N q p o.ask
    let d₁ := reference R N l
    have mp : 0<m := (exp_pos _).trans_le (floor q p pp cond req)
    have zp : 0<z := (exp_pos _).trans_le (floor l p pp lcond req')
    have τp : 0<own R N l p := (exp_pos _).trans_le (anchorLaw l p pp lcond req' .ordinary).1
    have dpos : 0<d₁ := pos_of_mul_pos_right τp zp.le
    have lp : 0<(l:ℝ) := Nat.cast_pos.mpr pl
    have bl : b≤C*(K*d₁) := (anchorLaw q p pp cond req o).2.1.trans
      (mul_le_mul_of_nonneg_left bnd C0)
    have pop := ratio q l p pr.pos pp pq lcond
    refine ⟨τp,(le_div_iff₀ qR).mpr ?_⟩
    calc
      _ = (((q:ℝ)*m)*b)/((l:ℝ)*own R N l p) := by ring
      _ ≤ (4*(l:ℝ)*z*(C*(K*d₁)))/((l:ℝ)*own R N l p) := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left bl (mul_nonneg qR.le mp.le)).trans
          (mul_le_mul_of_nonneg_right pop (mul_nonneg C0 (mul_nonneg K0 dpos.le))))
        (mul_nonneg lp.le τp.le)
      _ = _ := by
        change _/(l*(z*d₁))=_
        field_simp [lp.ne',zp.ne',dpos.ne'] <;> ring
  constructor
  · intro internal k hk
    let P := 2^k
    let o := mode R N k
    have edges := bandEdges hk
    have req : requests R N q 1 := by simp only [requests,internal,Bool.false_eq_true,if_false];exact ⟨True.intro,qhi.trans cuts.2⟩
    have bounds (l : ℕ) (hl : l∈band k) :
        l.Prime ∧ alphabet mainD a N≤l ∧ l≤parentCap R N := by
      obtain ⟨iv,prime⟩ := mem_filter.mp hl
      have ll := mem_Ioc.mp iv
      exact ⟨prime,(cuts.1.trans edges.1).trans ll.1.le,ll.2.trans edges.2⟩
    have inBand :
        ref o.ask ⌊anchor R N q⌋₊ (height d N*alphabet d (value R.width) N)≤
          ∑p∈band k,FixedContentBand.dens (exponent R N) ⌊anchor R N q⌋₊ p/p := by
      dsimp only [o]
      rw [mode,dif_pos hk]
      change (∑p∈CompleteBandMoment.allowed P (height d N*alphabet d (value R.width) N),
        1*FixedContentBand.dens (exponent R N) ⌊anchor R N q⌋₊ p/p)≤_
      simp only [one_mul]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
    have each (l : ℕ) (hl : l∈band k) :
        parentCoefficient R N l*(AuxiliaryTwentyReferences.ref R N q 1*
          AuxiliaryLocalCount.envelope R N q 1 o.ask)≤4*C*K/(q:ℝ) := by
      obtain ⟨lp,llo,lhi⟩ := bounds l hl
      have req' : requests R N l 1 := by simp only [requests,internal,Bool.false_eq_true,if_false];exact ⟨True.intro,lhi⟩
      have lcond : l=1 ∨ l.Prime ∧ alphabet mainD a N≤l := Or.inr ⟨lp,llo⟩
      have d₀ : 0≤reference R N l := refNonneg (.ordinary (e:=exponent R N)) _ (height d N)
      have loc (p : ℕ) (hp : p∈band k) :
          FixedContentBand.dens (exponent R N) ⌊anchor R N q⌋₊ p/p≤(K*reference R N l)/(p:ℝ) := by
        have pb := bounds p hp
        have pwin := mem_Ioc.mp (mem_filter.mp hp).1
        have lwin := mem_Ioc.mp (mem_filter.mp hl).1
        exact div_le_div_of_nonneg_right (divided q p l pr.pos qhi pb.1.pos pb.2.2 lp.pos lhi
          (pwin.2.trans (Nat.mul_le_mul_left _ lwin.1.le)) (lwin.2.trans (Nat.mul_le_mul_left _ pwin.1.le))) (Nat.cast_nonneg _)
      have sum : (∑p∈band k,FixedContentBand.dens (exponent R N) ⌊anchor R N q⌋₊ p/p)≤K*reference R N l := calc
        _ ≤ ∑p∈band k,(K*reference R N l)/(p:ℝ) := sum_le_sum loc
        _ = (K*reference R N l)*(∑p∈band k,1/(p:ℝ)) := by simp only [mul_sum,mul_one_div]
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg K0 d₀) (harmonic k)
      exact (upper 1 l lp.pos lcond req req' (by decide) (oneCap.trans pcap) o (inBand.trans sum)).2
    have h := max'_mem (insert 0 ((band k).image (parentCoefficient R N))) (insert_nonempty _ _)
    change coefficient R N k∈insert 0 ((band k).image (parentCoefficient R N)) at h
    rcases mem_insert.mp h with e|hw
    · rw [e,zero_mul]
      positivity
    · obtain ⟨l,hl,eq⟩ := mem_image.mp hw
      rw [←eq]
      exact each l hl
  · intro source p pp pP
    have req : requests R N q p := by simp only [requests,source,if_true];exact ⟨pP,qhi⟩
    have req' : requests R N 1 p := by simp only [requests,source,if_true];exact ⟨pP,Nat.pow_pos (by decide)⟩
    have x := upper p 1 (by decide) (Or.inl rfl) req req' pp (pP.trans pcap) .ordinary
      (divided q 1 1 pr.pos qhi (by decide) oneCap (by decide) oneCap (by decide) (by decide))
    simpa only [sourceCoefficient,Mode.ask,Nat.cast_one,one_mul] using x

end AuxiliaryIncomingReferenceBudget
#print axioms AuxiliaryIncomingReferenceBudget.price
