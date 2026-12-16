module

public import AuxiliaryObservedTape
public import MainParentChildIncidences

@[expose] public section

/-! Astra 6.2. The actual auxiliary points and divided polynomial
values on the common original field. An arbitrary retained-point
mask is removed only by a pointwise inequality. -/
noncomputable section
namespace AuxiliaryActualIncidence
open Finset FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryTaggedPopulation
open OriginalMainCalibration PhysicalPointTest
open AuxiliaryPrintedNativeMoments (hits)
open MainParentChildIncidences (tapeForm)
open FieldIncidences (Point incoming norm slope)
open scoped Classical BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4200000

def carrier (p y M V Q r : ℕ) : Finset Point :=
  AuxiliaryTaggedPoints.points 1 p y M V Q r 0

theorem pointIff {p q y M V Q r : ℕ} [Fact q.Prime] (s : ZMod q) (ad : admissible q Q r s)
    (v : Point) :
    v∈AuxiliaryTaggedPoints.points q p y M V Q r s ↔
      v∈carrier p y M V Q r ∧ v.2.Coprime q ∧ slope q v=s.val := by
  let k := PhysicalRationalHistogram.numerator Q r p v
  have numer (hq : k∈tagNumerators q y M V p) : k∈tagNumerators 1 y M V p := by
    obtain ⟨ran,sm,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨ran,sm,Nat.coprime_one_right _⟩
  have denominator (hq : v.2∈keptDen V q p) : v.2∈keptDen V 1 p := by
    obtain ⟨neq,h⟩ := mem_erase.mp hq
    have bb := (mem_erase.mp h).2
    exact mem_erase.mpr ⟨neq,mem_erase.mpr ⟨(denominatorData bb).1.ne_one,bb⟩⟩
  have pr : q.Prime := Fact.out
  constructor
  · intro hv
    obtain ⟨ab,hk,heq,sl⟩ := mem_filter.mp hv
    obtain ⟨a,b⟩ := mem_product.mp ab
    have bc := (AuxiliaryTaggedEnergy.eraseCoprime (Or.inr pr) b).2
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a,denominator b⟩,numer hk,heq,Subsingleton.elim _ _⟩,bc,?_⟩
    have bn : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr bc).ne_zero
    unfold FieldIncidences.slope
    rw [sl,mul_assoc,mul_inv_cancel₀ bn,mul_one]
  · rintro ⟨hv,bc,sl⟩
    obtain ⟨ab,hk,heq,_⟩ := mem_filter.mp hv
    obtain ⟨a,b⟩ := mem_product.mp ab
    have bn : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr bc).ne_zero
    have neq : v.2≠q := fun z=>bn (by rw [z,ZMod.natCast_self])
    have bb : v.2∈keptDen V q p := by
      obtain ⟨bp,hb⟩ := mem_erase.mp b
      exact mem_erase.mpr ⟨bp,mem_erase.mpr ⟨neq,(mem_erase.mp hb).2⟩⟩
    have phase : (v.1:ZMod q)=s*(v.2:ZMod q) := by
      have eq : (v.1:ZMod q)*(v.2:ZMod q)⁻¹=s := ZMod.val_injective q sl
      rw [←eq,mul_assoc,inv_mul_cancel₀ bn,mul_one]
    have eq : Q*v.1+p*k=r*v.2 := heq
    have eqz := congrArg (fun j : ℕ=>(j:ZMod q)) eq
    simp only [Nat.cast_add,Nat.cast_mul] at eqz
    have nz : (k:ZMod q)≠0 := by
      intro k0
      rw [k0,mul_zero,add_zero,phase] at eqz
      have zero : ((r:ZMod q)-(Q:ZMod q)*s)*(v.2:ZMod q)=0 := by
        rw [sub_mul,mul_assoc,eqz,sub_self]
      exact (mul_ne_zero (sub_ne_zero.mpr ad) bn) zero
    have kc : k.Coprime q :=
      (pr.coprime_iff_not_dvd.mpr (fun dv=>nz ((ZMod.natCast_eq_zero_iff _ _).mpr dv))).symm
    have nn : k∈tagNumerators q y M V p := by
      obtain ⟨range,sm,_⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨range,sm,kc⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,bb⟩,nn,eq,phase⟩

theorem dividingTagEmpty {p q y M V Q r : ℕ} [Fact q.Prime] (s : ZMod q)
    (ad : admissible q Q r s) (pd : q∣p) : AuxiliaryTaggedPoints.points q p y M V Q r s=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨ab,_,eqn,phase⟩ := mem_filter.mp hv
  have den := (AuxiliaryTaggedEnergy.eraseCoprime (Or.inr (Fact.out : q.Prime)) (mem_product.mp ab).2).2
  have bn : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr den).ne_zero
  let k := PhysicalRationalHistogram.numerator Q r p v
  have eq : Q*v.1+p*k=r*v.2 := eqn
  have eqz := congrArg (fun j : ℕ=>(j:ZMod q)) eq
  simp only [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff p q).mpr pd,zero_mul,add_zero] at eqz
  have zero : ((r:ZMod q)-(Q:ZMod q)*s)*(v.2:ZMod q)=0 := by
    rw [sub_mul,mul_assoc,←phase,eqz,sub_self]
  exact (mul_ne_zero (sub_ne_zero.mpr ad) bn) zero

theorem nativeValue {n q Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (v : Point) (dv : q∣norm (tapeForm Q r f xs) v) :
    FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)=
      norm (tapeForm Q r f xs) v/q := by
  exact Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr dv)

theorem candidatesEq {n q p y M V Q r Y : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (s : ZMod q) (ad : admissible q Q r s) :
    FieldIncidences.candidates (tapeForm Q r f xs) (carrier p y M V Q r) Y q s.val =
      (AuxiliaryTaggedPoints.points q p y M V Q r s).filter
        (fun v=>q∣norm (tapeForm Q r f xs) v ∧
          SmoothIntervals.smooth Y (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))) := by
  ext v
  simp only [FieldIncidences.candidates,FieldIncidences.parents,mem_filter,pointIff s ad]
  constructor
  · rintro ⟨⟨base,bc,dv,sm⟩,sl⟩
    exact ⟨⟨base,bc,sl⟩,dv,(nativeValue f xs v dv).symm ▸ sm⟩
  · rintro ⟨⟨base,bc,sl⟩,dv,sm⟩
    exact ⟨⟨base,bc,dv,(nativeValue f xs v dv) ▸ sm⟩,sl⟩

theorem candidateCount {n q p y M V Q r e : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (s : ZMod q) (mark : marked Q r f s xs) (len : xs.length=n+2) :
    ((FieldIncidences.candidates (tapeForm Q r f xs) (carrier p y M V Q r) (2^e) q s.val).card:ℝ)=
      ∑v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
        (test (.ordinary (e:=e))).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
  rw [candidatesEq f xs s mark.1]
  have dvd (v : Point) (hv : v∈AuxiliaryTaggedPoints.points q p y M V Q r s) :
      q∣norm (tapeForm Q r f xs) v := by
    obtain ⟨_,bc,sl⟩ := (pointIff s mark.1 v).mp hv
    apply (FieldIncidences.rootAtSlope _ v bc).mpr
    rw [sl,MainParentChildIncidences.onMark f s xs len mark]
    exact mark.2.2
  change _=∑v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
    if SmoothIntervals.smooth (2^e)
      (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) then (1:ℝ) else 0
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨hv,_hd,sm⟩
    exact ⟨hv,sm⟩
  · rintro ⟨hv,sm⟩
    exact ⟨hv,dvd v hv,sm⟩

theorem sourceBound {n q p y M V Q r e : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (s : ZMod q) (ad : admissible q Q r s) (keep : Point→Prop) :
    (FieldIncidences.X (tapeForm Q r f xs) ((carrier p y M V Q r).filter keep) (2^e) 1 0 q s.val:ℝ)≤
      ∑v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
        (test (.ordinary (e:=e))).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
  let F := tapeForm Q r f xs
  let S := (carrier p y M V Q r).filter keep
  let Ω := (FieldIncidences.candidates F S (2^e) 1 0).filter (FieldIncidences.atChild F 1 q s.val)
  let P := AuxiliaryTaggedPoints.points q p y M V Q r s
  let U := fun v=>(test (.ordinary (e:=e))).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))
  have cover : ∀v∈Ω,v∈P ∧ U v=1 := by
    intro v hv
    obtain ⟨h₁,hq⟩ := mem_filter.mp hv
    obtain ⟨hp,_⟩ := mem_filter.mp h₁
    obtain ⟨ha,_,_,sm⟩ := mem_filter.mp hp
    have base := (mem_filter.mp ha).1
    obtain ⟨unit,sl,dv⟩ := hq
    simp only [Nat.div_one] at dv sm
    have mem := (pointIff s ad v).mpr ⟨base,unit,sl⟩
    have sm' := Nat.mem_smoothNumbers_of_dvd sm (Nat.div_dvd_of_dvd dv)
    refine ⟨mem,?_⟩
    change ScalarPopulations.ordinary (2^e) _=1
    rw [nativeValue f xs v dv,ScalarPopulations.ordinary]
    exact if_pos (show SmoothIntervals.smooth (2^e) (norm F v/q) from sm')
  change (Ω.card:ℝ)≤∑v∈P,U v
  calc
    _ = ∑v∈Ω,U v := by
      rw [sum_congr rfl (fun v hv=>(cover v hv).2),sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun v hv=>(cover v hv).1)
      (fun v _ _=>((test (.ordinary (e:=e))).unit _).1)

theorem bandBound {n q p y M V Q r e e' P : ℕ} [Fact q.Prime] {ω : ℝ} (ω0 : 0<ω)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (s : ZMod q) (ad : admissible q Q r s)
    (w : ℕ→ℝ) (lo : 2^e'≤P) (hi : 2*P≤2^e)
    (wt : ∀l∈CompleteBandMoment.band P,ω≤w l ∧ w l≤1) (keep : Point→Prop) :
    let F := tapeForm Q r f xs
    let S := (carrier p y M V Q r).filter keep
    let o : Mode e e' ω ω0 := .octave P w lo hi wt
    (∑l∈CompleteBandMoment.band P,∑t∈range l,w l*(FieldIncidences.X F S (2^e') l t q s.val:ℝ))≤
      ∑v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
        (test o.ask).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
  intro F S o
  let I := incoming F S q s.val
  let U := fun v=>(test o.ask).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))
  have cover (v : Point) (hv : v∈I) :
      v∈AuxiliaryTaggedPoints.points q p y M V Q r s ∧ q∣norm F v := by
    obtain ⟨base,u,sl,dv⟩ := mem_filter.mp hv
    exact ⟨(pointIff s ad v).mpr ⟨(mem_filter.mp base).1,u,sl⟩,dv⟩
  apply (FieldIncidences.incomingBand F S (CompleteBandMoment.band P) (2^e') q s.val w
    (fun l hl=>(mem_filter.mp hl).2.pos) (fun l hl=>ω0.le.trans (wt l hl).1)).trans
  calc
    _ = ∑v∈I,U v := by
      apply sum_congr rfl
      intro v hv
      dsimp only [U]
      rw [nativeValue f xs v (cover v hv).2]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun v hv=>(cover v hv).1)
      (fun v _ _=>(test o.ask).unit _ |>.1)

theorem ownCount {n p y M V Q r e : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    ((FieldIncidences.candidates (tapeForm Q r f xs) (carrier p y M V Q r) (2^e) 1 0).card:ℝ)=
      ∑v∈carrier p y M V Q r,
        (test (.ordinary (e:=e))).read (FifthChildPointCase.value 1 Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
  change _=∑v∈carrier p y M V Q r,
    if SmoothIntervals.smooth (2^e)
      (FifthChildPointCase.value 1 Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) then (1:ℝ) else 0
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext v
  have sl : slope 1 v=0 := by
    change ((v.1:ZMod 1)*(v.2:ZMod 1)⁻¹).val=(0:ZMod 1).val
    exact congrArg ZMod.val (Subsingleton.elim _ _)
  simp only [FieldIncidences.candidates,FieldIncidences.parents,mem_filter,Nat.coprime_one_right,one_dvd,
    Nat.div_one,nativeValue f xs v (one_dvd _),true_and,sl,and_true]
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,Nat.coprime_one_right _,h.2⟩⟩

theorem completeChild {n l q Q r N : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (S : Finset Point) (Y t : ℕ) (s : ZMod q) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (full : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (Qq : Q.Coprime q) (Nq : ¬q∣N) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (hit : 0<FieldIncidences.X (tapeForm Q r f xs) S Y l t q s.val) :
    marked Q r f s xs := by
  let F := tapeForm Q r f xs
  obtain ⟨v,hv⟩ := card_pos.mp hit
  obtain ⟨parent,child⟩ := mem_filter.mp hv
  have each := (mem_filter.mp (mem_filter.mp parent).1).2
  have dvd := (FieldIncidences.parentChild each.2.1 child.2.2 each.2.2).1
  have root : FieldIncidences.isRoot F q s.val :=
    child.2.1 ▸ (FieldIncidences.rootAtSlope F v child.1).mp dvd
  have eq : F=sampledForm Q r f xs := by dsimp only [F,tapeForm]; rw [←full]
  rw [eq] at root
  have hs := completedRootAdmissible f Qq Nq anchor s xs len root
  apply (FifthIncomingDebit.markSupport f s hs len).mpr
  unfold PhysicalFiniteSampler.accepts
  refine ⟨full,?_⟩
  change FieldIncidences.isRoot
    (sampledForm Q r f (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))) q s.val
  rwa [←full]

end AuxiliaryActualIncidence
#print axioms AuxiliaryActualIncidence.candidateCount
#print axioms AuxiliaryActualIncidence.sourceBound
#print axioms AuxiliaryActualIncidence.bandBound
