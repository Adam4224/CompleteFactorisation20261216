module

public import BitYSparseFields
public import BitXUncutPublic

@[expose] public section

/-! Bound the demand list by the actual recorded private-row volumes.
Whenever the paid queue completes, it contributes exactly one pivot row
per distinct demand. The tag, auxiliary slot and returned word all refer
to the very same entered field call. -/
namespace BitYSparse
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitFlagScan (Meter atom record walk)
open BitAuxiliaryPaidDrive (Pay)
open BitAuxiliaryNumberSchedule (Schedule)
open BitPublicPivotDebit (needed)
open PrivateFactorSearchLoop (consReturned)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

abbrev volume (rs : Records) := (walk record rs).bits
abbrev wordBits (w : Word) := (walk atom w).bits

theorem flat_walk {α β : Type} (f : α→Meter) (g : α→List β)
    (h : ∀ x,(g x).length≤(f x).bits) (xs : List α) :
    (xs.flatMap g).length≤(walk f xs).bits := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append]
    exact (Nat.add_le_add (h x) ih).trans (Nat.le_succ _)

theorem word_occurrences (w : Word) :
    (w.flatMap (fun x=>x.rational.map Prod.fst)).length≤wordBits w := by
  apply flat_walk
  intro x
  rw [List.length_map]
  have h := BitFlagScan.length_le BitFlagScan.pair x.rational
  simp only [atom,BitFlagScan.join]
  omega

theorem row_occurrences (rs : Records) :
    (rs.flatMap (fun r=>r.2.flatMap (fun x=>x.rational.map Prod.fst))).length≤volume rs := by
  apply flat_walk
  intro r
  apply (word_occurrences r.2).trans
  exact (Nat.le_add_left _ _).trans (Nat.le_succ _)

theorem demand_count {k N : ℕ} [NeZero N] (S : Schedule) (rows : Returned (LatePrivateCutoffs.raw k N))
    (v : ℕ) (vol : ∀ x∈rows,volume x.2≤v) :
    (needed (k:=k) (N:=N) S rows).length ≤ rows.length*v := by
  rw [BitPublicPivotDebit.needed_value,BitPublicPivotCursor.demands]
  apply (List.destutter_sublist _ _).length_le.trans
  rw [List.length_mergeSort]
  apply (List.length_filter_le _ _).trans
  unfold RetainedPivotQueue.occurrences
  rw [List.flatMap_def,List.length_flatten,List.map_map]
  apply BitFlagLists.sum_bound
  exact fun x hx=>(row_occurrences x.2).trans (vol x hx)

theorem queue_rows {N s : ℕ} (tick : ℕ) (atPrime : ℕ→Pay (Outcome N (Fin s×Word))) (ps : List ℕ)
    (bits tail : List Bool) (ws : List ((ℕ×ℕ)×(Fin s×Word)))
    (hit : (BitPublicPaidPivot.queue tick atPrime ps bits).2=some (.row ws,tail)) :
    ws.length = ps.length ∧ ∀ w∈ws,w.1.2=1 ∧ w.1.1∈ps ∧
      ∃ x y : List Bool, (atPrime w.1.1 x).2=some (.row w.2,y) := by
  induction ps generalizing bits ws with
  | nil =>
    simp only [BitPublicPaidPivot.queue,BitAuxiliaryPaidDrive.ret,Option.some.injEq,
      Prod.mk.injEq,Outcome.row.injEq] at hit
    rw [←hit.1]
    simp
  | cons p ps ih =>
    simp only [BitPublicPaidPivot.queue,BitAuxiliaryPaidPoint.extra,BitAuxiliaryPaidDrive.bind] at hit
    rcases first : (atPrime p bits).2 with _|⟨_|w|⟨d,h⟩,rest⟩
    · simp [first] at hit
    · simp [first,BitAuxiliaryPaidDrive.ret] at hit
    case some.factor => simp [first,BitAuxiliaryPaidDrive.ret] at hit
    simp only [first,BitAuxiliaryPaidDrive.map] at hit
    rcases next : (BitPublicPaidPivot.queue tick atPrime ps rest).2 with _|⟨_|more|⟨d,h⟩,last⟩
      <;> simp [next,consReturned] at hit
    obtain ⟨rfl,rfl⟩ := hit
    obtain ⟨cnt,seen⟩ := ih rest more next
    constructor
    · simp [cnt]
    · intro z mem
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨rfl,List.mem_cons_self,bits,rest,first⟩
      · obtain ⟨a,b,c⟩ := seen z later
        exact ⟨a,List.mem_cons_of_mem _ b,c⟩

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.queue_rows
set_option linter.hashCommand false in
#print axioms BitYSparse.demand_count
