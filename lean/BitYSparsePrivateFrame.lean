module

public import BitYSparseFrame

@[expose] public section

/-! Both main-source frame types through the decoded rank and actual
guarded report inputs. The internal frame restores its prime in the
algebraic list. The top frame has no such restoration. -/
namespace BitYSparse
open SmallFactorStreamedTrials (Input)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitScreenArithmeticGenusPrefix (Trial)
open BitPrivateRecursiveInput (Schedule legalTest)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (genus : Trial)
  (N Q r : ℕ) {n : ℕ}

theorem internal_frame (p : ℕ) (s : ZMod p) (cfg : BitPrivateInternalInput.Params)
    (F : FieldIncidences.Form (n+2)) (bad : ℤ) (child : ∀ q : ℕ,ZMod q→Input (Outcome N Word))
    (b h : ℕ) (pp : 0<p) (label : p.size≤b) (width : Width cfg.fieldSize cfg.width Q r b)
    (big : 3*N.size<b) (room : cfg.room=N.size+1) (ok : ∀ q t,Yields (child q t) (Short (budget N b h))) :
    Yields (BitPrivateInternalInput.live rh grh genus N p Q r s.val cfg F bad child)
      (fun z=>Short (budget N b (h+1)) z.2) := by
  refine drive_bound _ _ _ _ _ ?_
  unfold BitPrivateInternalInput.trial BitPrivateRankInput.rankThen
  refine Yields.bind (Yields.any _) ?_
  intro rank _
  unfold BitPrivateInternalInput.afterRank
  split
  · exact Yields.pure trivial
  · rename_i v hit
    dsimp only
    refine Yields.map (point_bound (width.coordinates s pp hit) (rational_ok _ _ _ _ _ _ _ big)
      (internal_ok _ _ _ _ _ _ _ _ _ _ big) (fun alg=>private_children _ _ _ _ v alg _ ok)) ?_
    intro z fresh
    apply Fresh.internal fresh |>.mono
    rw [room]
    exact (Nat.add_le_add_right (Nat.add_le_add_left label _) _).trans (budget_step N b h)

theorem top_frame (p : ℕ) (cfg : BitPrivateTopInput.Params) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (child : ∀ q : ℕ,ZMod q→Input (Outcome N Word))
    (b h : ℕ) (pp : 0<p) (width : Width cfg.fieldSize cfg.width Q r b)
    (big : 3*N.size<b) (ok : ∀ q t,Yields (child q t) (Short (budget N b h))) :
    Yields (BitPrivateTopInput.run rh grh genus N p Q r cfg f xs bad child)
      (fun z=>Short (budget N b (h+1)) z.2) := by
  refine drive_bound _ _ _ _ _ ?_
  unfold BitPrivateTopInput.trial BitPrivateRankInput.rankThen
  refine Yields.bind (Yields.any _) ?_
  intro rank _
  unfold BitPrivateTopInput.afterRank
  split
  · exact Yields.pure trivial
  · rename_i v hit
    dsimp only
    refine Yields.mono (point_bound (width.coordinates _ pp hit) (rational_ok _ _ _ _ _ _ _ big)
      (combined_ok _ _ _ _ _ _ _ _ big) (fun alg=>private_children _ _ _ _ v alg _ ok)) ?_
    intro z fresh
    exact fresh.short.mono (le_trans (by omega : stepWord N b (budget N b h) ≤ _)
      (budget_step N b h))

def MainWidths (N Q r b : ℕ) (S : Schedule) :=
  ∀ j : ℕ, let x := S.atLevel (j+1); Width x.frame.fieldSize x.frame.width Q r b ∧ x.bits+1≤b ∧ x.frame.room=N.size+1

theorem legal_pos {terminal top p : ℕ} (test : legalTest terminal top p=true) : 0<p := by
  simp only [legalTest,Bool.and_eq_true,decide_eq_true_iff] at test
  exact (Nat.zero_le _).trans_lt test.2.1

theorem recurse (S : Schedule) (F : FieldIncidences.Form (n+2)) (bad : ℤ) (b : ℕ)
    (width : MainWidths N Q r b S) (big : 3*N.size<b)
    (h j p : ℕ) (s : ZMod p) (pp : 0<p) :
    Yields (BitPrivateRecursiveInput.run rh grh genus N Q r S F bad h j p s)
      (Short (budget N b h)) := by
  induction h generalizing j p with
  | zero => rw [BitPrivateRecursiveInput.run]; exact Yields.pure trivial
  | succ h ih =>
    rw [BitPrivateRecursiveInput.run]
    dsimp only
    split
    case isFalse => exact Yields.pure trivial
    rename_i fit
    split
    · exact Yields.mono (ih _ p s pp) (fun _ z=>z.mono (budget_mono _ _ (Nat.le_succ _)))
    obtain ⟨geom,depth,room⟩ := width j
    have label := Nat.size_le_size fit
    rw [Nat.size_pow] at label
    refine Yields.map (internal_frame rh grh genus N Q r p s _ F bad _ b h pp
      (label.trans depth) geom big room ?_) (fun _ z=>z)
    intro q t
    by_cases ok : legalTest S.terminal S.maxLabel q=true
    · simp only [ite_eq_left ok]
      exact ih _ q t (legal_pos ok)
    · simp only [ite_eq_right ok]
      exact Yields.pure trivial

theorem launch (S : Schedule) (F : FieldIncidences.Form (n+2)) (bad : ℤ) (b : ℕ)
    (width : MainWidths N Q r b S) (big : 3*N.size<b)
    (h j p : ℕ) (s : ZMod p) :
    Yields (BitPrivateRecursiveInput.launch rh grh genus N Q r S F bad h j p s)
      (Short (budget N b h)) := by
  unfold BitPrivateRecursiveInput.launch
  split
  · refine Yields.pure ?_
    change 1≤budget N b h
    unfold budget
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  split
  · exact recurse _ _ _ _ _ _ _ _ _ _ width big h j p s (legal_pos ‹_›)
  · exact Yields.pure trivial

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.launch
set_option linter.hashCommand false in
#print axioms BitYSparse.top_frame
