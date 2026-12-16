module

public import PhysicalArchiveHigh
public import NativePrintedNorms
public import NativeMixedPrepared
import all PrivatePhysicalColumns

@[expose] public section

/-! Astra 6.2. Put the signed rational entries, prime/slope bits
and shared norm valuations of each physical retained row inside
the public allowance fixed before the private tapes are sampled. -/
noncomputable section
namespace PhysicalArchiveBudget
open NativeMixedLedger NativeFixedLedger NativeMixedPrepared NativePrintedExtras
open PhysicalArchiveHigh PhysicalRationalRoom PhysicalPivotPool RetainedMatrixCompact
open Finset KalaiAdaptiveTranscript FifthSignedSourceWord PrivateWordProduct
open PrivatePhysicalColumns (rowColumn)
open MainReturnedNormFactors (ValidNorm)
open PublicDependencyLedger SelectedFieldColumns
open private zeroColumn from PrivatePhysicalColumns
open scoped Classical BigOperators
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

theorem norm_bit {d : ℕ} (G : FieldIncidences.Form d) (ws : Records) (p : ℕ)
    (valid : ∀w∈ws,∀a∈w.2,ValidNorm G a) :
    (normExponent ws p : ZMod 2)=rowColumn ws (fun W=>normSum G W p) := by
  rw [NativePrintedNorms.formula ws G p valid,rowColumn]
  simp only [Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_mul,normSum]

theorem prime_of_norm {d : ℕ} (G : FieldIncidences.Form d) (ws : Records) (p : ℕ)
    (nonzero : rowColumn ws (fun W=>normSum G W p)≠0) : p.Prime := by
  by_contra no
  apply nonzero
  have zero (a : MainInternalRequestLoop.Atom) : (FieldIncidences.norm G a.point).factorization p=0 := by
    by_contra nz
    exact no (Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr nz))
  have per (W : MainInternalRequestLoop.Word) : normSum G W p=0 := by
    unfold normSum
    induction W with
    | nil => rfl
    | cons a ws ih => rw [List.map_cons,List.sum_cons,zero a,Nat.cast_zero,zero_add,ih]
  exact zeroColumn _ _ (fun W _=>per W.2)

variable {N raw k : ℕ} [NeZero N] {Obs Result : Type*} (L : Log Obs Records Result raw)
variable (F : Family N k) (val : Fin raw→ZMod N)
variable {ws : List ((ℕ×ℕ)×(Fin k×MainInternalRequestLoop.Word))}
variable (pu : (L.retained.map Prod.fst).Nodup) (au : (ws.map (Prod.fst ∘ Prod.fst)).Nodup)
variable (I : Input (N:=N) (F:=FieldSlot k) (B:=RationalKey) (K:=F.K)
  (Atom:=fun _=>AtomKey raw) (Probe:=F.Probe) (Aux:=ℕ) L)

theorem original
    (bound : I.ledger=NativeFixedLedger.Archive.fixed (PhysicalRationalRoom.archive L ws) F val pu au)
    (extra_eq : I.extra=NativePrintedExtras.extra (PhysicalRationalRoom.archive L ws) F pu au)
    (G : NativeMixedPrepared.Family.Guards F) (T : NativeMixedPrepared.Family.ProbeBook F)
    (rows : ∀r: (PhysicalRationalRoom.archive L ws).Row,NativeMixedPrepared.Archive.RowData (PhysicalRationalRoom.archive L ws) F r ((PhysicalRationalRoom.archive L ws).target val r))
    (badNZ : ∀j,F.bad j≠0) (fields : List (Fin k)) (bits : Book (data F) N L)
    (returned : execute (data F) N fields L bits=.row ws)
    (lead : ∀j∈fields,(data F j).form (Fin.last (data F j).degree)∣(data F j).bad)
    (privateRat : ∀r∈L.retained,∀w∈r.2,PrivatePhysicalColumns.coveredRational N w.2)
    (privateHigh : ∀r∈L.retained,high F r.2 none) :
    PhysicalColumnBudget.Support I slotID (2^FifthWindowCase.baseBits N) F.bad := by
  let fixed:=NativeFixedLedger.Archive.fixed (PhysicalRationalRoom.archive L ws) F val pu au
  let embed:=NativeFixedLedger.Archive.rowEmbed (PhysicalRationalRoom.archive L ws) pu au
  have preimage (r) (hr : r∈I.ledger.retained) : ∃x:(PhysicalRationalRoom.archive L ws).Row,embed x=r := by
    rw [bound] at hr
    obtain ⟨x,_,eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hr).1
    exact ⟨x,eq⟩
  have highs:=PhysicalArchiveHigh.rows L F fields bits returned lead privateHigh
  have origin (j : FieldSlot k) : j∈I.ledger.fields := by rw [bound];exact mem_univ _
  refine ⟨?_,fun j _=>badNZ j,?_,?_,?_,?_⟩
  · rw [bound]
    exact fun j _=>NativeMixedPrepared.Archive.fixed_prepared (PhysicalRationalRoom.archive L ws) F G T val rows pu au j
  · intro r hr p nz
    obtain ⟨x,rfl⟩:=preimage r hr
    rw [bound] at nz
    have same : fixed.er (embed x) (.prime p)=(PhysicalRationalRoom.archive L ws).sparse x (.prime p) := er_on _ _ _ _ _
    exact PhysicalRationalRoom.prime (data F) fields bits returned lead privateRat x p
      (fun z=>nz (by simpa only [←same] using z))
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
    exact ideal_zero F (PhysicalRationalRoom.archive L ws) val pu au highs x j z.1 z.2 pr large good
  · intro r hr p nz
    obtain ⟨x,rfl⟩:=preimage r hr
    rw [extra_eq] at nz
    have same : (NativePrintedExtras.extra (PhysicalRationalRoom.archive L ws) F pu au).norm (embed x) p=normExponent ((PhysicalRationalRoom.archive L ws).record x) p :=
      NativeFixedProblem.extend_image embed (fun y=>normExponent ((PhysicalRationalRoom.archive L ws).record y) p) 0 x
    rw [same,norm_bit _ _ _ (rows x).normAtoms] at nz
    have prime:=prime_of_norm _ _ _ nz
    refine ⟨prime.one_le,?_⟩
    by_cases sm : p≤2^FifthWindowCase.baseBits N
    · exact Or.inl sm
    · have divides : (p:ℤ)∣F.bad ((PhysicalRationalRoom.archive L ws).origin x) := by
        by_contra no
        exact nz ((highs x p prime (lt_of_not_ge sm) no).2)
      exact Or.inr ⟨(PhysicalRationalRoom.archive L ws).origin x,origin _,Nat.mem_primeFactors.mpr
        ⟨prime,Int.natCast_dvd.mp divides,Int.natAbs_ne_zero.mpr (badNZ _)⟩⟩
end PhysicalArchiveBudget
