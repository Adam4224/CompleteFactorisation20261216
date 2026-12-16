module

public import BitYPublicCommit
public import BitYPublicReached
public import BitYSparseAuxSchedule

@[expose] public section

/-! The bit volume of the reached auxiliary words bounds copied atoms.
The positional fuel separately bounds the number of words, including
empty words. Both estimates use the actual scheduled continuation. -/
noncomputable section
namespace BitYPublic.Commit
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (RReport)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open FifthPrintedGateWiring (Report)
open FifthRecursiveSourceExecution (sourceCommit)
open BitYSetup.Field (OutcomeR)
set_option maxRecDepth 34000
set_option maxHeartbeats 4800000
variable {a b c d e f g x y z t u ρ η : T} {i j k n : ℕ}
open BitYSparse (Yields Holds Short auxWord auxBits AuxFits)
open BitPrivateChildrenInput (children)
open BitAuxiliaryPaidDrive (cursor)
open BitAuxiliaryNumberSchedule (mount Frame)
open Mounted (Context Child Present)
open BitYBackend (Rate)
open Filter
variable {N : ℕ}

theorem count_words (child : ℕ → SmallFactorStreamedTrials.Input (Outcome N Word))
    (fuel : ℕ) (qs : List ℕ) :
    Yields (children child fuel qs) (Holds (fun ws => ws.length ≤ fuel)) := by
  induction fuel generalizing qs with
  | zero =>
    cases qs with
    | nil => rw [children]; exact Yields.pure (show 0≤0 from le_rfl)
    | cons => rw [children]; exact Yields.pure trivial
  | succ n ih =>
    cases qs with
    | nil => rw [children]; exact Yields.pure (show 0≤n+1 from Nat.zero_le _)
    | cons q qs =>
      rw [children]
      refine Yields.bind (Yields.any _) ?_
      intro x _
      cases x with
      | failed | factor => exact Yields.pure trivial
      | row w =>
        refine Yields.map (ih qs) ?_
        intro y hy
        cases y with
        | failed | factor => trivial
        | row ws => exact Nat.succ_le_succ (show ws.length ≤ n from hy)

def budget (k N : ℕ) := 300*(N.size+1)+30*((N.size+1)*auxWord k N+1)+800

theorem budget_rate (k : ℕ) (X : ℕ → Type) :
    Rate 0 (fun N (_ : X N) => budget k N) := by
  have s := Rate.bits (X:=X) |>.add (Rate.c 1)
  have w := Rate.small (X:=X) (BitYSparse.Small.aux k)
  exact (((Rate.c 300).left s).add ((Rate.c 30).left ((s.left w).add (Rate.c 1)))).add (Rate.c 800)

variable {C : Context} {R : Frame} {child : Child C.N}

theorem child_size (same : C.S=mount k C.N)
    (fits : AuxFits C.S C.Q C.r (auxBits k C.N) (C.S.first::C.S.tail))
    (present : Present C R child) :
    ∀ q t, Yields (cursor (child q t)) (Short (auxWord k C.N)) := by
  obtain ⟨rows,⟨before,eq⟩,rfl⟩ := present
  have all : AuxFits C.S C.Q C.r (auxBits k C.N) rows := by
    intro r h
    apply fits r
    rw [eq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have big : 3*C.N.size < auxBits k C.N := by unfold auxBits; omega
  have len : rows.length ≤ (BitAuxiliaryNumberSchedule.table k).length := by
    have t := congrArg List.length eq
    rw [same,List.length_cons,List.length_append,List.length_cons] at t
    have := BitYSparse.aux_length k C.N
    omega
  intro q t
  have bound := BitYSparse.aux_internal C.rh C.grh C.fee C.tick C.N C.S C.Q C.r C.F C.bad
    (auxBits k C.N) big rows all
  exact (BitYSparse.aux_next C.N C.tick C.S (Mounted.recur C rows) bound q t).mono
    (fun _ h => h.mono (BitYSparse.budget_mono _ _ len))

theorem enough (same : C.S=mount k C.N)
    (fits : AuxFits C.S C.Q C.r (auxBits k C.N) (C.S.first::C.S.tail))
    (present : Present C R child) (v : ℕ × ℕ) (alg : Report) :
    Yields (cursor (BitAuxiliaryPaidReport.descend C.S.base (C.N.size+1) C.bad child v alg))
      (fun o => charge o ≤ budget k C.N) := by
  have length : Yields (cursor (BitAuxiliaryPaidReport.descend C.S.base (C.N.size+1) C.bad child v alg))
      (Holds (fun ws => ws.length ≤ C.N.size+1)) := by
    rw [BitAuxiliaryPaidReport.descend_value,BitYSparse.children_same]
    exact count_words _ _ _
  have bound := BitYSparse.auxiliary_children C.S.base (C.N.size+1) C.bad child v alg
    (auxWord k C.N) (child_size same fits present)
  intro o w t hit
  have l := length o w t hit
  have b := bound o w t hit
  cases o with
  | failed | factor => simp only [charge,budget]; omega
  | row ws =>
    change ws.length ≤ C.N.size+1 at l
    have f := (BitFlagScan.length_le BitFlagScan.atom ws.flatten).trans
      (show BitYSparse.wordBits ws.flatten ≤ (C.N.size+1)*auxWord k C.N+1 from b)
    simp only [charge,price,budget]
    omega

end BitYPublic.Commit
#print axioms BitYPublic.Commit.enough
#print axioms BitYPublic.Commit.budget_rate
