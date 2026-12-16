module

public import AuxiliaryLiteralSearchSets
public import MainExecutedRationalGate

@[expose] public section

/-! Astra 6.2. The two actual ordinary auxiliary reports act on the
physical raw rank, with the tagged division on the rational side or the
marked division on the algebraic side. -/
noncomputable section
namespace AuxiliaryExecutedArguments
open Finset FifthIncoming FifthOwnRationalPopulation
open FifthChildRationalPopulation (rawBox)
open FifthPrintedGateWiring (accepts acceptsSmooth rawChecks)
open AuxiliaryTaggedPopulation (keptDen)
open FieldIncidences (Point norm slope)
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 3400000

def height (Q r : ℕ) (v : Point) := r*v.2-Q*v.1

def rational (p Q r : ℕ) (v : Point) : ℕ :=
  if p∣height Q r v then height Q r v/p else 0

def algebraic {n : ℕ} (q : ℕ) (F : FieldIncidences.Form n) (v : Point) : ℕ :=
  if q∣norm F v then norm F v/q else 0

theorem acceptedRational {y p Q r : ℕ} {v : Point} {fs : SmallPart.Factors}
    (h : accepts y (rational p Q r v) fs) :
    p∣height Q r v ∧ accepts y (height Q r v/p) fs := by
  by_cases d : p∣height Q r v
  · exact ⟨d,by simpa only [rational,if_pos d] using h⟩
  · exact ((by simpa only [rational,if_neg d,Nat.lt_irrefl] using h.1) : False).elim

theorem acceptedAlgebraic {n y q : ℕ} {F : FieldIncidences.Form n} {v : Point} {fs : SmallPart.Factors}
    (h : accepts y (algebraic q F v) fs) :
    q∣norm F v ∧ accepts y (norm F v/q) fs := by
  by_cases d : q∣norm F v
  · exact ⟨d,by simpa only [algebraic,if_pos d] using h⟩
  · exact ((by simpa only [algebraic,if_neg d,Nat.lt_irrefl] using h.1) : False).elim

private theorem taggedOfRaw {l q p y M V Q r : ℕ} {v : Point} {phase : ZMod l}
    (s : ZMod q) (pp : 0<p) (rpos : 0<r) (hv : v∈rawBox l M V Q r phase)
    (bp : v.2.Prime) (bq : v.2≠q) (bt : v.2≠p)
    (slopeEq : (v.1:ZMod q)=s*(v.2:ZMod q))
    (unit : ∀k : ℕ,SmoothIntervals.smooth y k → k.Coprime q)
    {fs : SmallPart.Factors} (checked : accepts y (rational p Q r v) fs) :
    v∈AuxiliaryTaggedPoints.points q p y M V Q r s := by
  obtain ⟨d,rat⟩ := acceptedRational checked
  let h:=height Q r v
  let k:=h/p
  have mul : p*k=h := Nat.mul_div_cancel' d
  obtain ⟨box,lt,lo,hi,_,_⟩ := mem_filter.mp hv
  obtain ⟨av,bv⟩ := mem_product.mp box
  have eq : Q*v.1+p*k=r*v.2 := by
    rw [mul]
    change Q*v.1+(r*v.2-Q*v.1)=r*v.2
    exact Nat.add_sub_of_le lt.le
  have sm : SmoothIntervals.smooth y k := acceptsSmooth rat
  have num : k∈tagNumerators q y M V p := by
    unfold tagNumerators SmoothDenominatorMarginal.numerators
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,sm,unit k sm⟩
    · apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<16) pp)).mpr
      have e : k*(16*p)=16*h := by rw [←mul]; ring
      rw [e]
      change M*V≤16*h at lo
      omega
    · apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) pp)).mpr
      have e : k*(8*p)=8*h := by rw [←mul]; ring
      rw [e]
      exact hi
  have aa : v.1<r*V+1 := by
    have b := Nat.le_mul_of_pos_left V rpos
    exact ((mem_range.mp av).trans_le b).trans (Nat.lt_succ_self _)
  have bb : v.2∈keptDen V q p := by
    exact mem_erase.mpr ⟨bt,mem_erase.mpr ⟨bq,mem_filter.mpr ⟨bv,bp⟩⟩⟩
  unfold AuxiliaryTaggedPoints.points RationalPointInverse.raw
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr aa,bb⟩,num,eq,slopeEq⟩

theorem sourceRational {p y M V Q r : ℕ} {v : Point}
    (pr : p.Prime) (rp : 0<r)
    (hv : v∈rawBox p M V Q r ((r:ZMod p)*(Q:ZMod p)⁻¹))
    (raw : rawChecks v) {fs : SmallPart.Factors}
    (checked : accepts y (rational p Q r v) fs) :
    v∈AuxiliaryTaggedPoints.points 1 p y M V Q r 0 := by
  obtain ⟨_,_,_,_,_,np⟩ := mem_filter.mp hv
  have bP : v.2≠p := fun h=>np (h ▸ dvd_rfl)
  exact taggedOfRaw 0 pr.pos rp hv raw.1 raw.1.ne_one bP
    (Subsingleton.elim _ _) (fun k _=>Nat.coprime_one_right k) checked

theorem internalRational {q y M V Q r : ℕ} {v : Point} {s : ZMod q}
    (pr : q.Prime) (small : y<q) (rp : 0<r)
    (hv : v∈rawBox q M V Q r s) (raw : rawChecks v) {fs : SmallPart.Factors}
    (checked : accepts y (rational 1 Q r v) fs) :
    v∈AuxiliaryTaggedPoints.points q 1 y M V Q r s := by
  obtain ⟨_,_,_,_,phase,nq⟩ := mem_filter.mp hv
  have bQ : v.2≠q := fun h=>nq (h ▸ dvd_rfl)
  have unit (k : ℕ) (sm : SmoothIntervals.smooth y k) : k.Coprime q := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    exact (not_le_of_gt small) (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm q pr dv))
  exact taggedOfRaw s (by decide) rp hv raw.1 bQ raw.1.ne_one phase unit checked

theorem cleanSourceArgument {n Y p y M V Q r : ℕ} {F : FieldIncidences.Form n} {v : Point}
    (hv : v∈FieldIncidences.candidates F (AuxiliaryActualIncidence.carrier p y M V Q r) Y 1 0) :
    SmoothIntervals.smooth y (rational p Q r v) ∧ SmoothIntervals.smooth Y (algebraic 1 F v) := by
  obtain ⟨hv,_⟩ := mem_filter.mp hv
  obtain ⟨rv,_,_,sm⟩ := mem_filter.mp hv
  obtain ⟨_,hk,eq,_⟩ := mem_filter.mp rv
  have h : height Q r v=p*PhysicalRationalHistogram.numerator Q r p v := by
    unfold height
    rw [←eq,Nat.add_sub_cancel_left]
  have dv : p∣height Q r v := h.symm ▸ dvd_mul_right _ _
  exact ⟨by simpa only [rational,if_pos dv,PhysicalRationalHistogram.numerator] using! (mem_filter.mp hk).2.1,
    by simpa only [algebraic,one_dvd,if_true] using sm⟩

theorem internalPointInCarrier {q y M V Q r : ℕ} [Fact q.Prime] {s : ZMod q} {v : Point}
    (hv : v∈AuxiliaryTaggedPoints.points q 1 y M V Q r s) :
    v∈AuxiliaryActualIncidence.carrier 1 y M V Q r := by
  obtain ⟨ab,mem,eq,_⟩ := mem_filter.mp hv
  obtain ⟨a,b⟩ := mem_product.mp ab
  obtain ⟨nb,has⟩ := mem_erase.mp b
  have h : v.2∈dens V := (mem_erase.mp has).2
  have den : v.2∈keptDen V 1 1 := mem_erase.mpr ⟨nb,mem_erase.mpr ⟨nb,h⟩⟩
  obtain ⟨rng,sm,_⟩ := mem_filter.mp mem
  have num : PhysicalRationalHistogram.numerator Q r 1 v∈tagNumerators 1 y M V 1 :=
    mem_filter.mpr ⟨rng,sm,Nat.coprime_one_right _⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨a,den⟩,num,eq,Subsingleton.elim _ _⟩

theorem sourceAlgebraic {n Y p y M V Q r : ℕ} {F : FieldIncidences.Form n} {v : Point}
    (hv : v∈AuxiliaryTaggedPoints.points 1 p y M V Q r 0) {fs : SmallPart.Factors}
    (checked : accepts Y (algebraic 1 F v) fs) :
    v∈FieldIncidences.candidates F (AuxiliaryActualIncidence.carrier p y M V Q r) Y 1 0 := by
  obtain ⟨dvd,accepted⟩ := acceptedAlgebraic checked
  have sl : FieldIncidences.slope 1 v=0 := by
    unfold FieldIncidences.slope
    rw [Subsingleton.elim ((v.1:ZMod 1)*(v.2:ZMod 1)⁻¹) 0]
    decide
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,Nat.coprime_one_right _,dvd,acceptsSmooth accepted⟩,sl⟩

theorem internalAlgebraic {n Y q y M V Q r : ℕ} {F : FieldIncidences.Form n} [Fact q.Prime]
    {s : ZMod q} {v : Point} (hv : v∈AuxiliaryTaggedPoints.points q 1 y M V Q r s)
    {fs : SmallPart.Factors} (checked : accepts Y (algebraic q F v) fs) :
    v∈FieldIncidences.candidates F (AuxiliaryActualIncidence.carrier 1 y M V Q r) Y q s.val := by
  obtain ⟨dvd,accepted⟩ := acceptedAlgebraic checked
  obtain ⟨ab,_,_,phase⟩ := mem_filter.mp hv
  have cop := (AuxiliaryTaggedEnergy.eraseCoprime (Or.inr (Fact.out : q.Prime)) (mem_product.mp ab).2).2
  have nz := ((ZMod.isUnit_iff_coprime _ _).mpr cop).ne_zero
  have sl : FieldIncidences.slope q v=s.val := by
    unfold FieldIncidences.slope
    rw [phase,mul_assoc,mul_inv_cancel₀ nz,mul_one]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨internalPointInCarrier hv,cop,dvd,acceptsSmooth accepted⟩,sl⟩

end AuxiliaryExecutedArguments
#print axioms AuxiliaryExecutedArguments.sourceRational
#print axioms AuxiliaryExecutedArguments.internalRational
#print axioms AuxiliaryExecutedArguments.sourceAlgebraic
#print axioms AuxiliaryExecutedArguments.internalAlgebraic
