module

public import PhysicalRationalRoom
public import NativeRowColumns

@[expose] public section

/-! Astra 6.2. The actual private and pivot rows contribute no high
ideal or absolute norm bit outside their own field's bad prime list. -/
noncomputable section
namespace PhysicalArchiveHigh
open NativeMixedLedger NativeFixedLedger PhysicalPivotPool PrivateWordProduct
open KalaiAdaptiveTranscript MainInternalRequestLoop FifthSourcePublicRow
open PrivatePhysicalColumns (rowColumn)
open MainReturnedNormFactors (ValidNorm)
open scoped Classical BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 15500
variable {N raw k : ℕ} {Obs Result : Type*} (L : Log Obs Records Result raw)
variable (F : Family N k)

def data (j : Fin k) : FieldData :=
  ⟨F.level (some j)+2,(F.proposal (some j)).Q,(F.proposal (some j)).r,
    (F.proposal (some j)).form,F.bad (some j)⟩

def normSum {d : ℕ} (G : FieldIncidences.Form d) (W : Word) (p : ℕ) : ZMod 2 :=
  (W.map (fun a=>((FieldIncidences.norm G a.point).factorization p:ZMod 2))).sum

def high (ws : Records) (j : FieldSlot k) : Prop :=
  ∀p : ℕ,p.Prime → 2^FifthWindowCase.baseBits N<p → ¬(p:ℤ)∣F.bad j →
    (∀s : ZMod p,rowColumn ws (fun W=>publicColumn (F.proposal j).form W p s)=0) ∧
    rowColumn ws (fun W=>normSum (F.proposal j).form W p)=0

theorem rows (fields : List (Fin k)) (bits : Book (data F) N L)
    {ws} (ret : execute (data F) N fields L bits=.row ws)
    (leading : ∀j∈fields,(data F j).form (Fin.last (data F j).degree)∣(data F j).bad)
    (main : ∀r∈L.retained,high F r.2 none) :
    let A:=PhysicalRationalRoom.archive L ws
    ∀r : A.Row,high F (A.record r) (A.origin r) := by
  intro A r
  cases r with
  | inl i => exact main (L.retained.get i) (List.get_mem _ ⟨_,i.isLt⟩)
  | inr i =>
    let x:=ws.get i
    have mem : x∈ws := List.get_mem _ ⟨_,i.isLt⟩
    have once : x.1.2=1 := (actualSource (data F) fields L bits ret mem).1
    intro p pr large good
    have above : AuxiliaryExecutedFrame.baseCap N<p := by rw [PhysicalPivotCoverage.lower_cutoff];exact large
    obtain ⟨ideals,norms⟩ := (PhysicalPivotRows.columns (data F) fields L bits (fun j=>slotID (some j))
      leading ret _ _ _ mem).2 p pr above good
    change (∀s : ZMod p,rowColumn [(x.1,x.2.2)] (fun W=>publicColumn (data F x.2.1).form W p s)=0) ∧
      rowColumn [(x.1,x.2.2)] (fun W=>normSum (data F x.2.1).form W p)=0
    simp only [rowColumn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,once,Nat.cast_one,one_mul]
    exact ⟨ideals,norms⟩

theorem ideal_zero [NeZero N] (A : Archive raw k) (value : Fin raw→ZMod N)
    (pu : (A.privateRows.map Prod.fst).Nodup) (au : (A.pivotRows.map (fun p=>p.1.1)).Nodup)
    (h : ∀r : A.Row,high F (A.record r) (A.origin r))
    (r : A.Row) (j : FieldSlot k) (p : ℕ) (s : ZMod p) (pr : p.Prime)
    (large : 2^FifthWindowCase.baseBits N<p) (good : ¬(p:ℤ)∣F.bad j) :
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

theorem label_prime {N' : ℕ} {K : Type*} [Field K] [NumberField K] {A J : Type*}
    (P : PublicComplete.Problem N' K A J) (z : SelectedFieldColumns.Label) (hz : z∈SelectedFieldColumns.labels P) :
    z.1.Prime := by
  obtain ⟨i,_,hp⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz).1
  obtain ⟨p,mem,rfl⟩ := Finset.mem_image.mp hp
  exact Nat.prime_of_mem_primeFactors mem
end PhysicalArchiveHigh
