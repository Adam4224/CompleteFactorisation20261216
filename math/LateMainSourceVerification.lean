module

public import LateSourceCommonQuota

@[expose] public section

/-! Astra 6.2. Each late source factor report is evaluated at exactly
the rational and algebraic arguments defining its physical count. -/
noncomputable section
namespace LateMainSourceVerification
open Filter Finset Real FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open FieldIncidences (Point)
open MainRoutedRational
open NativeLateMainSchedule (sourceWidth childCeiling)
open NativeLateMainFixedTag (rationalPoints)
open NativeLateMainFixedCount (ordinary)
open LateSourceCommonQuota (domain)
open FifthPrintedGateWiring (accepts acceptsSmooth rationalArgument algebraicArgument rawChecks)
open scoped Classical Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 3500000
theorem rationalVerifiedPoint {win : Fin 5} {k N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) (pQ : p<Q) {v : Point} (hv : v∈domain k N win p Q r)
    (basic : rawChecks v) {L : SmallPart.Factors}
    (checked : accepts (rationalCutoff N) (rationalArgument p Q r v) L) :
    v∈rationalPoints k N win p Q r := by
  letI : Fact p.Prime := ⟨pp⟩
  let h := r*v.2-Q*v.1
  let u := rationalArgument p Q r v
  simp only [domain,FifthChildRationalPopulation.rawBox,mem_filter,mem_product] at hv
  with_reducible rcases hv with ⟨⟨av,bv⟩,lt,lo,hi,phase,_⟩
  have q0 : (Q:ZMod p)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr
    (primeCoprime pp (fieldPrimeData hQ).1 pQ).symm).ne_zero
  have congruence : (Q:ZMod p)*(v.1:ZMod p)=(r:ZMod p)*(v.2:ZMod p) := by
    rw [phase]
    field_simp [q0]
  have d : p∣h := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp only [h]
    rw [Nat.cast_sub lt.le]
    push_cast
    rw [congruence,sub_self]
  have mul : p*u=h := Nat.mul_div_cancel' d
  have phaseEq : Q*v.1+p*u=r*v.2 := by rw [mul,Nat.add_sub_of_le lt.le]
  have num : u∈nums (rationalCutoff N) (fieldHeight N) (sourceWidth k N win) p := by
    unfold nums tagNumerators SmoothDenominatorMarginal.numerators
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,acceptsSmooth checked,Nat.coprime_one_right _⟩
    · apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<16) pp.pos)).mpr
      have e : u*(16*p)=16*h := by rw [←mul]; ring
      rw [e]
      change fieldHeight N*sourceWidth k N win≤16*h at lo
      omega
    · apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) pp.pos)).mpr
      have e : u*(8*p)=8*h := by rw [←mul]; ring
      rw [e]
      exact hi
  have r1 : 1≤r := by have m := (mem_Ioc.mp hr).1; omega
  have aa : v.1<r*sourceWidth k N win+1 := by
    have b := (Nat.mul_le_mul_right (sourceWidth k N win) r1)
    rw [one_mul] at b
    exact ((mem_range.mp av).trans_le b).trans (Nat.lt_succ_self _)
  unfold rationalPoints points FifthOwnRationalPopulation.dens RationalPointInverse.raw
  apply mem_filter.mpr
  simp only [childDenominators,PhysicalRationalHistogram.numerator]
  have bp : v.2.Prime := basic.1
  dsimp only [u,rationalArgument] at num phaseEq
  with_reducible
    exact ⟨mem_product.mpr ⟨mem_range.mpr aa,mem_filter.mpr ⟨bv,bp⟩⟩,num,phaseEq,Subsingleton.elim _ _⟩

theorem algebraicVerifiedPoint {win : Fin 5} {k N n p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    {xs : List (Option ℤ)} (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    {v : Point} (hv : v∈rationalPoints k N win p Q r) {L : SmallPart.Factors}
    (checked : accepts (childCeiling k N win) (algebraicArgument n Q r f xs v) L) :
    v∈ordinary k N win p Q r f xs := by
  simp only [ordinary,if_pos done,mem_filter]
  with_reducible refine ⟨hv,?_⟩
  have sm := acceptsSmooth checked
  simpa only [FifthOwnFieldCount.fieldValue,←done,algebraicArgument,FieldIncidences.norm] using sm

theorem rationalCleanPoint {win : Fin 5} {k N p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes (fieldHeight N))
    (hr : r∈offsets (fieldHeight N)) {v : Point} (hv : v∈rationalPoints k N win p Q r) :
    rawChecks v ∧ SmoothIntervals.smooth (rationalCutoff N) (rationalArgument p Q r v) := by
  unfold rationalPoints at hv
  have point := by
    with_reducible exact @physical (rationalCutoff N) (fieldHeight N) (sourceWidth k N win) p Q r pp.pos hQ hr v hv
  obtain ⟨_,_,primitive,_,hb,k,hk,eq⟩ := point
  have he : rationalArgument p Q r v=k := by
    unfold rationalArgument
    rw [←eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pp.pos]
  exact ⟨⟨(denominatorData hb).1,primitive⟩,he ▸ (tagData pp.pos hk).2.2.2.1⟩

theorem algebraicCleanPoint {win : Fin 5} {k N n p Q r : ℕ} (f : FieldIncidences.Form (n+2))
    {xs : List (Option ℤ)} {v : Point} (hv : v∈ordinary k N win p Q r f xs) :
    SmoothIntervals.smooth (childCeiling k N win) (algebraicArgument n Q r f xs v) := by
  have done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    simp only [ordinary,if_neg h,Finset.notMem_empty] at hv
  simp only [ordinary,if_pos done,mem_filter] at hv
  simpa only [FifthOwnFieldCount.fieldValue,←done,algebraicArgument,FieldIncidences.norm] using hv.2



end LateMainSourceVerification
set_option linter.hashCommand false in
#print axioms LateMainSourceVerification.rationalVerifiedPoint
set_option linter.hashCommand false in
#print axioms LateMainSourceVerification.algebraicVerifiedPoint
