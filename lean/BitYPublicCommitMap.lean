module

public import BitYPublicCandidate
public import BitYPublicCommitRate

@[expose] public section

/-! The emitted successful algebraic branch. Charge the positional
descent separately. Only a completed read applies the commit closure. -/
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
open BitYFlagLaunch (first)
open BitAuxiliaryPaidDrive (Pay cursor)
open Transaction (Bound)
open BitYSparse (AuxFits auxBits)
open BitAuxiliaryNumberSchedule (mount Frame)
open Mounted (Context Child Present)
open Floor.Rank (encode)
variable {N p : ℕ} {r s : Report} {v : ℕ × ℕ} {o : Outcome N (List Word)}
  {bits rest : List Bool} {w : T}

noncomputable def mapped (g ρ : T) := T.pair mapper.right.right.right
  (push (.pair callback ρ) mapper.right.right (push g mapper.right ρ))

theorem short (h : Call g (.bits bits) (.pair (num n) .nil) i) (ρ : T) :
    Call (mapped g ρ) (.bits bits) (.pair (num n) .nil) (i+500) := by
  have c := within_eval% mapper.right.right.right at (T.pair (.bits bits) (mapped g ρ))
    using [first h]
  exact Call.body (c.mono (by omega))

theorem full (h : Call g (.bits bits) (.pair (num n) (.pair (.pair z (.bits rest)) .nil)) i)
    (u : Call (.pair callback ρ) z w j) :
    Call (mapped g ρ) (.bits bits) (.pair (num n) (.pair (.pair w (.bits rest)) .nil))
      (i+j+500) := by
  have c := within_eval% mapper.right.right.right at (T.pair (.bits bits) (mapped g ρ))
    using [first h,first u]
  exact Call.body (c.mono (by omega))

theorem selected {work : Pay (Outcome N (List Word))}
    (env : Saved N p v x y f ρ) (hr : RReport r x) (hs : RReport s y)
    (make : Call f y g i) (run : Call g (.bits bits) (.pair (num (work bits).1) z) j)
    (ok : RRead (OutcomeR N (RL RWord)) (work bits).2 z)
    (cap : ∀ o t, (work bits).2=some (o,t) → charge o ≤ n) :
    Bound accept ρ bits (BitAuxiliaryPaidDrive.map work (result p v r s) bits)
      (i+j+n+1200) := by
  have a : Within accept ρ (mapped g ρ) (i+17) :=
    (Within.app (.app .lam (make.run env.children env.alg) .lam) .lam .lam).mono (by omega)
  unfold BitAuxiliaryPaidDrive.map
  dsimp only
  cases eq : (work bits).2 with
  | none =>
    rw [eq] at ok
    change z=.nil at ok
    subst z
    exact ⟨_,_,_,_,a,short run ρ,rfl,by omega⟩
  | some t =>
    obtain ⟨o,tail⟩ := t
    rw [eq] at ok
    obtain ⟨_,rfl,b,c,rfl,hb,hc⟩ := ok
    obtain rfl := BitYProbeCount.input_eq hc
    obtain ⟨w,hw,h⟩ := callback_run env hr hs hb
    have bound : charge (o,tail).1 ≤ n := cap o tail eq
    exact ⟨_,_,_,_,a,full run hw,⟨_,rfl,_,_,rfl,h,bool_bits tail⟩,by omega⟩

variable {C : Context} {R : Frame} {child : Child C.N}

theorem candidate
    (same : C.S=mount k C.N)
    (fits : AuxFits C.S C.Q C.r (auxBits k C.N) (C.S.first::C.S.tail))
    (present : Present C R child)
    (env : Saved C.N p v x y f ρ) (hr : RReport r x) (hs : RReport s y)
    (make : Call f y g i)
    (run : let work := BitAuxiliaryPaidReport.descend C.S.base (C.N.size+1) C.bad child v s
           Call g (.bits bits) (.pair (num (work bits).1) z) j ∧
           RRead (OutcomeR C.N (RL RWord)) (work bits).2 z) :
    let work := BitAuxiliaryPaidReport.descend C.S.base (C.N.size+1) C.bad child v s
    Bound accept ρ bits (BitAuxiliaryPaidDrive.map work (result p v r s) bits)
      (i+j+budget k C.N+1200) := by
  intro work
  exact selected (work:=work) env hr hs make run.1 run.2
    (fun o t eq => enough same fits present v s o bits t eq)

end BitYPublic.Commit
#print axioms BitYPublic.Commit.candidate
