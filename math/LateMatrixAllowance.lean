module

public import PhysicalArchiveBudget
public import LateAuxiliaryPivotQueue

@[expose] public section

/-! Astra 6.2. Bound the actual sparse archive at the limiting pivot threshold, including multiplicities, norm, ideal, bad-prime and probe columns. -/
noncomputable section
namespace LateMatrixAllowance
open NativeMixedLedger NativeFixedLedger PhysicalPivotPool PrivateWordProduct
open KalaiAdaptiveTranscript MainInternalRequestLoop FifthSourcePublicRow
open PrivatePhysicalColumns (rowColumn)
open MainReturnedNormFactors (ValidNorm)
open PhysicalArchiveHigh (normSum label_prime)
open PhysicalRationalRoom (prime_in_word denominator_in_field)
open PhysicalArchiveBudget (norm_bit prime_of_norm)
open PublicDependencyLedger SelectedFieldColumns RetainedMatrixCompact PrintedPublicMatrixLayout
open Finset NativePrintedExtras FifthSignedSourceWord
open scoped Classical BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 15500
variable {N raw k : ℕ} {Obs Result : Type*} (L : Log Obs Records Result raw)
variable (F : Family N k)

def high (Y : ℕ) (ws : Records) (j : FieldSlot k) : Prop :=
  ∀p : ℕ,p.Prime → Y<p → ¬(p:ℤ)∣F.bad j →
    (∀s : ZMod p,rowColumn ws (fun W=>publicColumn (F.proposal j).form W p s)=0) ∧
    rowColumn ws (fun W=>normSum (F.proposal j).form W p)=0

theorem ideal_zero (Y : ℕ) [NeZero N] (A : Archive raw k) (value : Fin raw→ZMod N)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup)
    (h : ∀r : A.Row,high F Y (A.record r) (A.origin r))
    (r : A.Row) (j : FieldSlot k) (p : ℕ) (s : ZMod p) (pr : p.Prime)
    (large : Y<p) (good : ¬(p:ℤ)∣F.bad j) :
    (NativeFixedLedger.Archive.fixed A F value pu au).bit
      (NativeFixedLedger.Archive.rowEmbed A pu au r) (.ideal j ⟨p,s⟩)=0 := by
  rw [show (NativeFixedLedger.Archive.fixed A F value pu au).bit
      (NativeFixedLedger.Archive.rowEmbed A pu au r) (.ideal j ⟨p,s⟩)=
        (A.ledger F value).bit r (.ideal j ⟨p,s⟩) from NativeFixedLedger.bit_on _ _ _ _ _]
  rw [NativeRowColumns.ideal_list]
  by_cases atField : A.origin r=j
  · subst j
    rw [Archive.fieldRecord,if_pos rfl]
    exact (h r p pr large good).1 s
  · rw [Archive.fieldRecord,if_neg atField];rfl

variable [NeZero N] (val : Fin raw→ZMod N)
variable {ws : List ((ℕ×ℕ)×(Fin k×MainInternalRequestLoop.Word))}
variable (pu : (L.retained.map Prod.fst).Nodup) (au : (ws.map (Prod.fst ∘ Prod.fst)).Nodup)
variable (I : Input (N:=N) (F:=FieldSlot k) (B:=RationalKey) (K:=F.K)
  (Atom:=fun _=>AtomKey raw) (Probe:=F.Probe) (Aux:=ℕ) L)

theorem support
    (bound : I.ledger=NativeFixedLedger.Archive.fixed (PhysicalRationalRoom.archive L ws) F val pu au)
    (extra_eq : I.extra=NativePrintedExtras.extra (PhysicalRationalRoom.archive L ws) F pu au)
    (idx : ℕ) (queue : I.pivots=LateAuxiliaryPivotQueue.demanded idx N L)
    (setup : ∀f∈I.ledger.fields,Prepared (I.ledger.field f)) (badNZ : ∀f,F.bad f≠0)
    (norms : ∀r : (PhysicalRationalRoom.archive L ws).Row,∀w∈(PhysicalRationalRoom.archive L ws).record r,
      ∀a∈w.2,ValidNorm (F.proposal ((PhysicalRationalRoom.archive L ws).origin r)).form a)
    (primes : ∀r : (PhysicalRationalRoom.archive L ws).Row,∀w∈(PhysicalRationalRoom.archive L ws).record r,
      ∀a∈w.2,∀pe∈a.rational,pe.1.Prime)
    (highs : ∀r : (PhysicalRationalRoom.archive L ws).Row,high F (LateAuxiliarySchedule.baseCut idx N)
      ((PhysicalRationalRoom.archive L ws).record r) ((PhysicalRationalRoom.archive L ws).origin r))
    (pivotKeys : ∀t∈ws,t.1.1∈I.pivots)
    (signed : ∀t∈ws,∀q,LateAuxiliarySchedule.baseCut idx N<q →
      (NativePhysicalExponents.sparse (slotID (some t.2.1)) [(t.1,t.2.2)] (.prime q):ZMod 2)=if q=t.1.1 then 1 else 0) :
    PhysicalColumnBudget.SupportFor I slotID (LateAuxiliarySchedule.baseCut idx N) F.bad I.pivots := by
  let fixed:=NativeFixedLedger.Archive.fixed (PhysicalRationalRoom.archive L ws) F val pu au
  let embed:=NativeFixedLedger.Archive.rowEmbed (PhysicalRationalRoom.archive L ws) pu au
  have preimage (r) (hr : r∈I.ledger.retained) : ∃x:(PhysicalRationalRoom.archive L ws).Row,embed x=r := by
    rw [bound] at hr
    obtain ⟨x,_,eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hr).1
    exact ⟨x,eq⟩
  have origin (j : FieldSlot k) : j∈I.ledger.fields := by rw [bound];exact mem_univ _
  refine ⟨setup,fun j _=>badNZ j,?_,?_,?_,?_⟩
  · intro r hr p nz
    obtain ⟨x,rfl⟩:=preimage r hr
    rw [bound] at nz
    have same : fixed.er (embed x) (.prime p)=(PhysicalRationalRoom.archive L ws).sparse x (.prime p) := er_on _ _ _ _ _
    let A:=PhysicalRationalRoom.archive L ws
    have h : (A.sparse x (.prime p):ZMod 2)≠0 := fun z=>nz (by simpa only [A,←same] using! z)
    obtain ⟨w,hw,a,ha,e,he⟩:=prime_in_word _ p (A.record x) h
    refine ⟨(primes x w hw a ha (p,e) he).one_le,?_⟩
    by_cases small : p≤LateAuxiliarySchedule.baseCut idx N
    · exact Or.inl small
    · right
      cases x with
      | inl i =>
        rw [queue]
        exact (LateAuxiliaryPivotQueue.demand_iff idx N L p).mpr
          ⟨lt_of_not_ge small,L.retained.get i,List.get_mem _ i,w,hw,a,ha,e,he⟩
      | inr i =>
        let t:=ws.get i
        have ht : t∈ws:=List.get_mem _ i
        have ne : p=t.1.1 := by
          by_contra no
          exact h ((signed t ht p (lt_of_not_ge small)).trans (if_neg no))
        simpa only [ne] using pivotKeys t ht
  · intro r hr j nz
    obtain ⟨x,rfl⟩:=preimage r hr
    rw [bound] at nz
    have same : fixed.er (embed x) (.denominator j)=(PhysicalRationalRoom.archive L ws).sparse x (.denominator j) := er_on _ _ _ _ _
    refine ⟨(PhysicalRationalRoom.archive L ws).origin x,origin _,denominator_in_field (slotID ((PhysicalRationalRoom.archive L ws).origin x)) j ((PhysicalRationalRoom.archive L ws).record x) ?_⟩
    exact fun z=>nz ((congrArg (fun t : ℤ=>(t:ZMod 2)) same).trans z)
  · intro r hr j _ z hz large
    obtain ⟨x,rfl⟩:=preimage r hr
    rw [bound] at hz ⊢
    have pr := label_prime _ z hz
    have good : ¬(z.1:ℤ)∣F.bad j := (mem_filter.mp hz).2.2
    exact ideal_zero F (LateAuxiliarySchedule.baseCut idx N) (PhysicalRationalRoom.archive L ws) val pu au highs x j z.1 z.2 pr large good
  · intro r hr p nz
    obtain ⟨x,rfl⟩:=preimage r hr
    rw [extra_eq] at nz
    have same : (NativePrintedExtras.extra (PhysicalRationalRoom.archive L ws) F pu au).norm (embed x) p=normExponent ((PhysicalRationalRoom.archive L ws).record x) p :=
      NativeFixedProblem.extend_image embed (fun y=>normExponent ((PhysicalRationalRoom.archive L ws).record y) p) 0 x
    rw [same,norm_bit _ _ _ (norms x)] at nz
    have prime:=prime_of_norm _ _ _ nz
    refine ⟨prime.one_le,?_⟩
    by_cases sm : p≤LateAuxiliarySchedule.baseCut idx N
    · exact Or.inl sm
    · have divides : (p:ℤ)∣F.bad ((PhysicalRationalRoom.archive L ws).origin x) := by
        by_contra no
        exact nz ((highs x p prime (lt_of_not_ge sm) no).2)
      exact Or.inr ⟨(PhysicalRationalRoom.archive L ws).origin x,origin _,Nat.mem_primeFactors.mpr
        ⟨prime,Int.natCast_dvd.mp divides,Int.natAbs_ne_zero.mpr (badNZ _)⟩⟩

end LateMatrixAllowance
set_option linter.hashCommand false in
#print axioms LateMatrixAllowance.support
