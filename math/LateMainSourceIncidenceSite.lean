module

public import NativeLateMainFixedCount
public import FifthSourceIncidence

@[expose] public section

/-! Astra 6.2. A smooth site lost to a child in the actual rounded source
contributes its uniquely tagged incidence at that same coefficient root. -/
noncomputable section
namespace LateMainSourceIncidenceSite

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling)
open FifthSourceIncidence (pointSlope)
open scoped Classical Topology BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 6800000

theorem chargedPoint {k N n p q P Q r : ℕ} [Fact q.Prime] (j : Fin 5)
    (hp : p∈sourcePrimes P) (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (qQ : q<Q) (qV : q≤sourceWidth k N j/2) (qN : ¬q∣N)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    {xs : List (Option ℤ)} (len : xs.length=n+2) {v : ℕ×ℕ}
    (hv : v∈NativeLateMainFixedCount.ordinary k N j p Q r f xs)
    (dv : q∣FieldIncidences.norm (sampledForm Q r f xs) v) :
    let s := pointSlope q v
    let V := sourceWidth k N j
    marked Q r f s xs ∧ v∈sourcePoints q (y N) (M N) V P Q r s ∧
      FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q (y N) (M N) V p ∧
      sourcePointTest q (childCeiling k N j) Q r f s v xs=1 := by
  intro s V
  have complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    simp only [NativeLateMainFixedCount.ordinary,if_neg h,Finset.notMem_empty] at hv
  have parts : v∈NativeLateMainFixedTag.rationalPoints k N j p Q r ∧
      SmoothIntervals.smooth (childCeiling k N j)
        (FifthOwnFieldCount.fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
    simpa only [NativeLateMainFixedCount.ordinary,if_pos complete,mem_filter] using hv
  obtain ⟨rv,sm0⟩ := parts
  change v∈points (rationalCutoff N) (fieldHeight N) V p Q r at rv
  have phys := by
    with_reducible
      exact @physical (rationalCutoff N) (fieldHeight N) V p Q r
        (sourcePrimeData hp).1.pos hQ hr v rv
  obtain ⟨_,_,_,_,hb,a,ha,eq⟩ := phys
  have bq := primeCoprime Fact.out (denominatorData hb).1 (qV.trans_lt (denominatorData hb).2.1)
  have qq := primeCoprime Fact.out (fieldPrimeData hQ).1 qQ
  have root : FieldIncidences.isRoot (sampledForm Q r f xs) q s.val :=
    (FieldIncidences.rootAtSlope _ v bq.symm).mp dv
  have adm := completedRootAdmissible f qq.symm qN anchor s xs len root
  have nones : none∉xs := by
    rw [complete]
    intro h
    obtain ⟨i,e⟩ := List.mem_ofFn.mp h
    exact Option.some_ne_none _ e
  have b0 : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr bq.symm).ne_zero
  have sl : (v.1:ZMod q)=s*(v.2:ZMod q) := by
    change (v.1:ZMod q)=((v.1:ZMod q)*(v.2:ZMod q)⁻¹)*(v.2:ZMod q)
    rw [mul_assoc,ZMod.inv_mul_of_unit _ (isUnit_iff_ne_zero.mpr b0),mul_one]
  have kq : a.Coprime q := by
    apply Nat.Coprime.symm
    apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
    intro kd
    have kz := (ZMod.natCast_eq_zero_iff a q).mpr kd
    have e := congrArg (fun a : ℕ => (a:ZMod q)) eq
    push_cast at e
    rw [kz,mul_zero,add_zero,sl,←mul_assoc] at e
    exact adm (mul_right_cancel₀ b0 e.symm)
  have ha' : a∈tagNumerators q (y N) (M N) V p := by
    obtain ⟨h,smooth,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h,smooth,kq⟩
  have height : FifthSourceIdealPair.rationalHeight Q r v=p*a := by
    unfold FifthSourceIdealPair.rationalHeight
    rw [←eq,Nat.add_sub_cancel_left]
  have tag : FifthSourceIdealPair.rationalHeight Q r v∈taggedNumerators q (y N) (M N) V p :=
    mem_image.mpr ⟨a,ha',height.symm⟩
  have point : v∈sourcePoints q (y N) (M N) V P Q r s := by
    simp only [NativeLateMainFixedTag.rationalPoints,points,FifthOwnRationalPopulation.dens,RationalPointInverse.raw,mem_filter] at rv
    simp only [sourcePoints,RationalPointInverse.raw,mem_filter]
    with_reducible refine ⟨rv.1,?_,?_,sl⟩
    · change FifthSourceIdealPair.rationalHeight Q r v / 1∈pooledNumerators q (y N) (M N) V P
      rw [Nat.div_one]
      exact mem_biUnion.mpr ⟨p,hp,tag⟩
    · change Q*v.1+1*(FifthSourceIdealPair.rationalHeight Q r v/1)=r*v.2
      simpa only [Nat.div_one,one_mul,height] using eq
  have sm : SmoothIntervals.smooth (childCeiling k N j) (FieldIncidences.norm (sampledForm Q r f xs) v) := by
    simpa only [FifthOwnFieldCount.fieldValue,←complete,FieldIncidences.norm] using sm0
  have sm' := Nat.mem_smoothNumbers_of_dvd sm (Nat.div_dvd_of_dvd dv)
  have mark : marked Q r f s xs := by
    unfold marked
    exact ⟨adm,nones,root⟩
  with_reducible refine ⟨mark,point,tag,?_⟩
  rw [sourcePointTest,if_pos ⟨nones,root,dv,sm'⟩]

end LateMainSourceIncidenceSite
set_option linter.hashCommand false in
#print axioms LateMainSourceIncidenceSite.chargedPoint
