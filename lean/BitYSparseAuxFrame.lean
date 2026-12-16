module

public import BitYSparseFrame

@[expose] public section

/-! Volumes of the words actually returned by each paid auxiliary
trial, including restoration of either kind of parent prime. -/
namespace BitYSparse
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay cursor map_value bill_value bind_value)
open BitAuxiliaryPaidPoint (extra_value point_value)
open BitAuxiliaryPaidMounted (frame internal source)
open BitAuxiliaryNumberSchedule (Schedule Frame)
open AuxiliaryExecutedFrame (Mode)
open LateAuxiliaryFloorRank (residue)
open ReachedAuxiliarySource (interval_iff)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
  (fee tick N : ℕ) (S : Schedule) (Q r : ℕ) {n : ℕ}
  (F : FieldIncidences.Form n) (bad : ℤ)

theorem aux_frame (R : Frame) (m : Mode)
    (child : ∀ q : ℕ,ZMod q→Pay (Outcome N Word))
    (b h : ℕ) (pp : 0<m.prime) (label : m.prime.size≤b)
    (width : Width S.height R.width Q r b) (big : 3*N.size<b)
    (ok : ∀ q t,Yields (cursor (child q t)) (Short (budget N b h))) :
    Yields (cursor (frame rh grh fee tick N S R m Q r F bad child))
      (fun z=>Short (budget N b (h+1)) z.2) := by
  rw [frame,extra_value,map_value,bill_value,aux_drive_eq]
  refine Yields.map (drive_bound _ _ _ _ (stepWord N b (budget N b h)) ?_) ?_
  · simp only [BitAuxiliaryPaidTrial.trial,extra_value,bind_value]
    refine Yields.bind (Yields.any _) ?_
    intro rank _
    simp only [BitAuxiliaryPaidTrial.atRank,extra_value,BitPrivateStripDecodePrice.decode_value]
    split
    · exact Yields.pure trivial
    · rename_i v hit
      rw [point_value]
      refine Yields.mono (point_bound (width.coordinates (residue Q r m) pp hit)
        (auxiliary_ok rh grh _ _ _ _ _ big) (auxiliary_ok rh grh _ _ _ _ _ big)
        (fun alg=>auxiliary_children _ _ _ _ v alg _ ok)) ?_
      exact fun _ fresh=>fresh.short
  · intro z hz
    exact (hz.auxiliary m).mono
      ((Nat.add_le_add_right (Nat.add_le_add_left label _) _).trans (budget_step N b h))

def AuxFits (S : Schedule) (Q r b : ℕ) (rows : List Frame) : Prop :=
  ∀ R ∈ rows,Width S.height R.width Q r b ∧ R.parent.size≤b

theorem aux_next (tick : ℕ) (S : Schedule) (child : ∀ q : ℕ,ZMod q→Pay (Outcome N Word))
    {w : ℕ} (ok : ∀ q t,Yields (cursor (child q t)) (Short w)) (q : ℕ) (s : ZMod q) :
    Yields (cursor (BitAuxiliaryPaidMounted.next tick S child q s)) (Short w) := by
  rw [BitAuxiliaryPaidMounted.next,extra_value]
  split
  · exact ok q s
  · exact Yields.pure trivial

theorem aux_internal (b : ℕ) (big : 3*N.size<b) (rows : List Frame) (fits : AuxFits S Q r b rows)
    (q : ℕ) (s : ZMod q) :
    Yields (cursor (internal rh grh fee tick N S Q r F bad rows q s))
      (Short (budget N b rows.length)) := by
  induction rows generalizing q with
  | nil => rw [internal]; exact Yields.pure trivial
  | cons R rs ih =>
    have rest : AuxFits S Q r b rs := fun T t=>fits T (List.mem_cons_of_mem _ t)
    rw [List.length_cons,internal,extra_value]
    split
    · rename_i small
      split
      · exact (ih rest q s).mono fun _ h=>h.mono (budget_mono _ _ (Nat.le_succ _))
      · rename_i large
        have good := fits R (List.mem_cons_self ..)
        rw [map_value]
        refine Yields.map (aux_frame rh grh fee tick N S Q r F bad R (.internal q s) _
          b rs.length (show 0<q by omega) ((Nat.size_le_size small).trans good.2) good.1 big
          (aux_next _ _ _ _ (ih rest))) ?_
        exact fun _ h=>h
    · exact Yields.pure trivial

theorem aux_source (b : ℕ) (big : 3*N.size<b) (fits : AuxFits S Q r b (S.first::S.tail)) (p : ℕ) :
    Yields (cursor (source rh grh fee tick N S Q r p F bad))
      (Short (budget N b (S.tail.length+1))) := by
  rw [source,extra_value]
  split
  · rename_i test
    obtain ⟨prime,_,small⟩ := (interval_iff rh grh _ _ _).mp test
    have rest : AuxFits S Q r b S.tail := fun T t=>fits T (List.mem_cons_of_mem _ t)
    have good := fits S.first (List.mem_cons_self ..)
    rw [map_value]
    refine Yields.map (aux_frame rh grh fee tick N S Q r F bad S.first (.source p) _
      b S.tail.length prime.pos ((Nat.size_le_size small).trans good.2) good.1 big
      (aux_next _ _ _ _ (aux_internal rh grh fee tick N S Q r F bad b big S.tail rest))) ?_
    exact fun _ h=>h
  · exact Yields.pure trivial

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.aux_source
