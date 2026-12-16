module

public import BitYPublicChildren

@[expose] public section

/-! Postprocessing a single returned child. Map allocates one cell
only on a complete read, keeping the suffix and debit unchanged. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

open ReachedFloorTrialDraft (prependWord)
open BitAuxiliaryPaidDrive (map)
variable {w : Word} {o : Outcome N (List Word)}

noncomputable def prepend := YPrograms.code.ReachedFloorTrialDraft.prependWord
noncomputable def headCap (N : ℕ) (x e : T) := T.pair prepend.right.right.right
  (push x prepend.right.right (push (num N) prepend.right e))
noncomputable def lifted (g h e : T) := T.pair mapper.right.right.right
  (push h mapper.right.right (push g mapper.right e))

theorem prepend_run (hw : RWord w x) (ho : OutcomeR N (RL RWord) o z) (e : T) :
    ∃ a, Call (headCap N x e) z a 450 ∧ OutcomeR N (RL RWord) (prependWord w o) a := by
  let u := T.pair z (headCap N x e)
  cases o with
  | failed =>
    have h := within_eval% prepend.right.right.right at u using [BitYFlagLaunch.tag (show z.left=.tag 0 from ho.1)]
    exact ⟨_,Call.body (h.mono (by omega)),rfl,trivial⟩
  | factor d hd =>
    have h := within_eval% prepend.right.right.right at u using [BitYFlagLaunch.tag (show z.left=.tag 2 from ho.1)]
    exact ⟨_,Call.body (h.mono (by omega)),rfl,ho.2.1,rfl,trivial⟩
  | row ws =>
    have h := within_eval% prepend.right.right.right at u using [BitYFlagLaunch.tag (show z.left=.tag 1 from ho.1)]
    exact ⟨_,Call.body (h.mono (by omega)),rfl,⟨_,_,rfl,hw,ho.2.1⟩,trivial⟩

theorem map_short (h : Call g (.bits bits) (.pair (num n) .nil) i) (f ρ : T) :
    Call (lifted g f ρ) (.bits bits) (.pair (num n) .nil) (i+500) := by
  have c := within_eval% mapper.right.right.right at (T.pair (.bits bits) (lifted g f ρ))
    using [first h]
  exact Call.body (c.mono (by omega))

theorem map_full (h : Call g (.bits bits) (.pair (num n) (yes z (.bits rest))) i)
    (u : Call f z y j) (ρ : T) :
    Call (lifted g f ρ) (.bits bits) (.pair (num n) (yes y (.bits rest))) (i+j+500) := by
  have c := within_eval% mapper.right.right.right at (T.pair (.bits bits) (lifted g f ρ))
    using [first h,first u]
  exact Call.body (c.mono (by omega))

theorem map_run {p : Pay (Outcome N (List Word))} (hw : RWord w x)
    (h : Call g (.bits bits) (.pair (num (p bits).1) z) i)
    (hz : RReply N (RL RWord) (p bits).2 z) (e : T) :
    let a := map p (prependWord w) bits
    ∃ y, Call (lifted g (headCap N x e) e) (.bits bits)
      (.pair (num a.1) y) (i+950) ∧ RReply N (RL RWord) a.2 y := by
  unfold BitAuxiliaryPaidDrive.map
  dsimp only
  cases eq : (p bits).2 with
  | none =>
    rw [eq] at hz
    change z=.nil at hz
    subst z
    exact ⟨_,(map_short h _ _).mono (by omega),rfl⟩
  | some t =>
    obtain ⟨o,tail⟩ := t
    rw [eq] at hz
    obtain ⟨_,rfl,b,c,rfl,hb,hc⟩ := hz
    obtain rfl := BitYProbeCount.input_eq hc
    obtain ⟨a,h',ha⟩ := prepend_run hw hb e
    exact ⟨_,map_full h h' e,⟨_,rfl,_,_,rfl,ha,bool_bits tail⟩⟩

end BitYPublic.Children
#print axioms BitYPublic.Children.map_run
