module

public import BitYPrivateColumns

@[expose] public section

/-! The optimized accumulator accepts the ordinary table relation. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

abbrev ColumnProbeR : Rel ProbeNumbers := fun p =>
  more (RI p.bad) (more (RN p.discriminant) (more (RN p.height)
    (more (RN p.precision) (more (RN p.count) (more (RN p.cap) (fun _ => True))))))

abbrev ColumnTableR (s : ℕ) : Rel (FieldSlot s → ProbeNumbers) := Arrow (RO (RF s)) (fun _ => ColumnProbeR)

private theorem finite_bound {S : Type} [Fintype S] (cost : S→ℕ) : ∃ c, ∀ s, cost s≤c := by
  classical
  exact ⟨∑ j,cost j,fun j => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)⟩

private theorem column_reads {s : ℕ} {a : FieldSlot s → ProbeNumbers} {t : T} (r : ColumnTableR s a t) :
    ∃ fee, ColumnReads a t fee := by
  classical
  have individual (i : FieldSlot s) : ∃ c v, Call t (columnSlot i) v c ∧ ColumnMeta (a i) v := by
    have repr : RO (RF s) i (columnSlot i) := by cases i <;> first | rfl | exact ⟨_,rfl,rfl⟩
    obtain ⟨v,⟨b,ρ,shape,ev⟩,r⟩ := r i _ repr
    obtain ⟨c,work⟩ := BitXHeap.Tree.counted ev
    exact ⟨c,v,⟨b,ρ,shape,exact_cost work⟩,⟨r.1,r.2.2.2.2.1⟩⟩
  choose fee v run rep using individual
  obtain ⟨bound,le⟩ := finite_bound fee
  exact ⟨bound,fun i => ⟨v i,(run i).mono (le i),rep i⟩⟩

theorem columns_rule (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun N => Arrow RN fun _ => Arrow RN fun _ => Arrow (ColumnTableR N.size) fun _ => RN)
      BitPrivateInitializedSlot.columns columnsCode ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  intro a t relation
  let B := 2^BitPrivateNumberSchedule.baseBits k N
  let F := columnFixed m B
  obtain ⟨fee,calls⟩ := column_reads relation
  obtain ⟨entryFee,charge⟩ := finite_bound (fun i => columnPartPrice F (a i))
  obtain ⟨width,room⟩ := finite_bound (fun i => (columnValue F (a i)).size)
  obtain ⟨prefixWidth,limit⟩ := finite_bound (fun i : Fin (N.size+1) => (columnPrefix F a i.val).size)
  have e (i : FieldSlot N.size) : columnPartPrice F (a i)≤entryFee ∧
      (columnValue F (a i)).size≤width+prefixWidth := ⟨charge i,(room i).trans (Nat.le_add_right _ _)⟩
  have w (j : ℕ) (fits : j≤N.size) : (columnPrefix F a j).size≤width+prefixWidth :=
    (limit ⟨j,Nat.lt_succ_of_le fits⟩).trans (Nat.le_add_left _ _)
  exact ⟨_,(columns_counted k N n m a t ρ fee entryFee (width+prefixWidth) calls e w).value,rfl⟩

end BitYPrivate
