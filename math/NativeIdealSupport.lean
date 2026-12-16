module

public import NativePrintedNorms

@[expose] public section

/-! Astra 6.2. Verified emitted ideal keys lie in the exact certificate
support of the concrete field, with no search of other rows. -/
noncomputable section
namespace NativeIdealSupport

open NativeMixedLedger NativeRetainedField NativeInitializedField
open NativeSparseIdealEntries NativeFixedLedger
open MainReturnedNormFactors (ValidNorm)
open MainInternalRequestLoop (Atom)
open FifthSourceIncidence (pointSlope)
open SelectedFieldColumns
open Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

variable {N raw k : ℕ} [NeZero N] (A : Archive raw k) (F : Family N k)

def eligible (j : FieldSlot k) (p : ℕ) : Prop :=
  p.Prime ∧ PublicIdealParity.goodPrime (A.fieldProblem F j).g (F.proposal j).A p ∧
    (A.fieldProblem F j).keep p

def entries (r : A.Row) (j : FieldSlot k) :=
  rowEntries (eligible A F j) (A.fieldRecord j r)

theorem label_support (r : A.Row) (j : FieldSlot k) (z : Label×ZMod 2)
    (valid : ∀ w ∈ A.fieldRecord j r, ∀ a ∈ w.2, ValidNorm (F.proposal j).form a)
    (h : z ∈ entries A F r j) : z.1 ∈ labels (A.fieldProblem F j) := by
  obtain ⟨w,hw,a,ha,pe,hpe,allow,slope⟩ := row_from_factor (eligible A F j) (A.fieldRecord j r) z h
  obtain ⟨i,wordAt⟩ := List.mem_iff_get.mp hw
  obtain ⟨u,atomAt⟩ := List.mem_iff_get.mp (show a ∈ ((A.fieldRecord j r).get i).2 by rw [wordAt]; exact ha)
  let c : A.Atom j := ⟨r,i,u⟩
  have eqAtom : A.atomAt j c = a := atomAt
  have normEq : normN (A.fieldProblem F j) c = FieldIncidences.norm (F.proposal j).form a.point := by
    change (((F.proposal j).f.scaleRoots ((A.atomAt j c).point.2:ℤ)).eval
      ((A.atomAt j c).point.1:ℤ)).natAbs = _
    rw [eqAtom]
    exact congrArg Int.natAbs ((F.proposal j).signedNorm a.point)
  obtain ⟨_,_,B,checked⟩ := valid w hw a ha
  have fact : pe.1 ∣ FieldIncidences.norm (F.proposal j).form a.point := checked.2.2 ▸
    MainTopChildWitness.entryDivides hpe (checked.2.1 pe hpe).2.2
  have nonzero := (allow.1.factorization_pos_of_dvd checked.1.ne' fact).ne'
  have actualLabel : label (A.fieldProblem F j) c pe.1 = ⟨pe.1,pointSlope pe.1 a.point⟩ := by
    have castEq : A.atomAt j c = a := eqAtom
    unfold label pointSlope
    simp only [NativeMixedLedger.Archive.fieldProblem, NativeRetainedField.problem,
      GuardedPublicDependency.RawField.problem, NativeRetainedField.raw, Int.cast_natCast, castEq]
  apply mem_filter.mpr
  refine ⟨mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨pe.1,?_ ,actualLabel.trans slope.symm⟩⟩,?_⟩
  · exact Finsupp.mem_support_iff.mpr (normEq.symm ▸ nonzero)
  · rw [slope]
    exact allow.2

theorem fixed_ideal [NeZero N] (value : Fin raw→ZMod N) (r : A.Row) (j : FieldSlot k)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p => p.1.1)).Nodup)
    (q : ℕ) (s : ZMod q) (keep : eligible A F j q)
    (verified : ∀ w ∈ A.fieldRecord j r, ∀ a ∈ w.2, ValidNorm (F.proposal j).form a) :
    (NativeFixedLedger.Archive.fixed A F value pu au).bit (NativeFixedLedger.Archive.rowEmbed A pu au r)
      (.ideal j ⟨q,s⟩) = atKey (entries A F r j) ⟨q,s⟩ :=
  fixed_bit A F value r j pu au (eligible A F j) q s keep keep.1 keep.2.1.1 verified

theorem eligible_label (j : FieldSlot k) (z : Label)
    (h : z ∈ labels (A.fieldProblem F j)) : eligible A F j z.1 := by
  obtain ⟨someAtom,good,keep⟩ := mem_filter.mp h
  obtain ⟨i,_,yes⟩ := mem_biUnion.mp someAtom
  obtain ⟨p,hp,eq⟩ := mem_image.mp yes
  have q : p = z.1 := congrArg Sigma.fst eq
  obtain ⟨prime,_,_⟩ := Nat.mem_primeFactors.mp (by simpa only [Nat.support_factorization] using hp)
  exact ⟨q ▸ prime,good,keep⟩

end NativeIdealSupport
