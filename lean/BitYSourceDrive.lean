module

public import BitYSourceRetry

@[expose] public section

/-! Whole-frame receipt. A short read is charged the full raw,
algebraic and candidate fee of its final attempt. -/
namespace BitYSource.Frame
open BitXCode BitYCost BitYPublic
open BitYSetup.Field (OutcomeR)
open BitYProbeCount (frame)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateFrameInput (drive charge)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
noncomputable section

variable {N raw alg cand i j k W R A C : ℕ}
  {p ρ b c x y g : T} {on : Prop} {bits : List Bool}
  {once : Input (Result N Unit)}

theorem drive_run (h : Runs on once g R A C) (bits : List Bool)
    (wr : raw.size≤W) (wa : alg.size≤W) (wc : cand.size≤W) :
    ResultBound on loop (env raw alg cand bits g)
      (run once raw alg cand bits) (price W R A C raw alg cand) := by
  induction raw generalizing bits alg cand with
  | zero =>
    have u : Within .arg (env 0 alg cand bits g) (state 0 alg cand bits) 2 := .arg
    have w := u.left
    rw [num_zero] at w
    exact ⟨_,_,w.no (accept_run Within.literal u.right.right.right),
      ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun _=>by unfold price; omega⟩
  | succ raw ih =>
    have u : Within .arg (env (raw+1) alg cand bits g) (state (raw+1) alg cand bits) 2 := .arg
    cases alg with
    | zero =>
      have w := u.right.left
      rw [num_zero] at w
      exact ⟨_,_,u.left.positive (Nat.succ_pos _)
          (w.no (accept_run Within.literal u.right.right.right)),
        ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun _=>by unfold price; omega⟩
    | succ alg =>
      cases cand with
      | zero =>
        have w := u.right.right.left
        rw [num_zero] at w
        exact ⟨_,_,u.left.positive (Nat.succ_pos _) (u.right.left.positive (Nat.succ_pos _)
            (w.no (accept_run Within.literal u.right.right.right))),
          ⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,fun _=>by unfold price; omega⟩
      | succ cand =>
        obtain ⟨x,i,e,t,bd⟩ := h bits
        have go := e.run Within.outer u.right.right.right
        obtain ⟨y,j,v,r,cost⟩ := back_run (once:=once) (g:=g) (R:=R) (A:=A) (C:=C)
          (on:=on) t bits wr wa wc (fun a c rest ha hc=>
            ih rest ((Nat.size_le_size (Nat.le_succ _)).trans wr)
              ((Nat.size_le_size ha).trans wa) ((Nat.size_le_size hc).trans wc))
        rw [again]
        refine ⟨_,_,u.left.positive (Nat.succ_pos _) (u.right.left.positive (Nat.succ_pos _)
          (u.right.right.left.positive (Nat.succ_pos _) (Within.app .lam go v))),r,fun paid=>?_⟩
        have b := bd paid
        have d := cost paid
        have q := conserve (W:=W) (R:=R) (A:=A) (C:=C) (raw:=raw) (alg:=alg)
          (cand:=cand) (once bits)
        omega

def enter (trial r a c t : T) := T.app (.mk (.literal loop) trial) (.mk r (.mk a (.mk c t)))

theorem invoke (h : Runs on once g R A C)
    (wr : raw.size≤W) (wa : alg.size≤W) (wc : cand.size≤W)
    {u v : T} {l m : ℕ}
    (he : Within p ρ g i) (hr : Within b ρ (num raw) j)
    (ha : Within c ρ (num alg) k) (hc : Within u ρ (num cand) l) (hw : Within v ρ (.bits bits) m) :
    ResultBound on (enter p b c u v) ρ (run once raw alg cand bits)
      (i+j+k+l+m+price W R A C raw alg cand+6) := by
  obtain ⟨out,n,e,r,le⟩ := drive_run h bits wr wa wc
  refine ⟨_,_,Within.app (.mk .literal he) (hr.mk (ha.mk (hc.mk hw))) e,r,fun pr=>?_⟩
  have b₀ := le pr
  omega

end
end BitYSource.Frame
set_option linter.hashCommand false in
#print axioms BitYSource.Frame.invoke
