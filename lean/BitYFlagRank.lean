module

public import BitYFlagLaunch
public import BitYPublicRankCall

@[expose] public section

/-! Resume the installed at-rank computation with the exact environment
captured by the count and binary prefix. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitPrivateBudgetedRank (Strip)
open BitYPublic.Transaction (Request Bound)
variable {C : Context} {R : Frame} {m : Mode} {t u g : T}

noncomputable def args (C : Context) (R : Frame) (m : Mode) (child : Child C.N) (rank : ℕ)
    (u g : T) (h : RMode m u) : Request :=
  ⟨C.rh,C.grh,C.fee,C.N,C.S.base,R.child,strip C R m,m,C.n,C.F,C.bad,child,rank,
    encode (strip C R m),u,C.v,g,⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,h⟩

noncomputable def resumeEnv (C : Context) (R : Frame) (m : Mode) (rank : ℕ) (u g ρ : T) :=
  push (num rank) resume (issue (strip C R m) (env C R u g ρ))

theorem resume_run {child : Child C.N} {rank W K L H : ℕ} {bits : List Bool}
    (h : RMode m u)
    (coef : ∀ l : Fin (C.n+1), Call C.v (num l.val) (integer (C.F l)) K)
    (width : ∀ l, (C.F l).natAbs.size ≤ W)
    (rest : (args C R m child rank u g h).Point (resumeEnv C R m rank u g ρ) bits L H) :
    let a := args C R m child rank u g h
    Bound resume (resumeEnv C R m rank u g ρ) bits (a.answer bits)
      (a.work W K L bits+350+a.visits H bits) := by
  let s := strip C R m
  let a := args C R m child rank u g h
  let e := resumeEnv C R m rank u g ρ
  obtain ⟨f,i,j,z,r,c,hz,le⟩ := a.run coef width rest
  have x15 := idx 15 (num C.fee) (env:=e) rfl
  have x14 := idx 14 (num C.N) (env:=e) rfl
  have x11 := idx 11 (num C.S.base) (env:=e) rfl
  have x10 := idx 10 (num R.child) (env:=e) rfl
  have x2 := idx 2 (encode s) (env:=e) rfl
  have x9 := idx 9 u (env:=e) rfl
  have x6 := idx 6 (num C.n) (env:=e) rfl
  have x5 := idx 5 C.v (env:=e) rfl
  have x4 := idx 4 (integer C.bad) (env:=e) rfl
  have x3 := idx 3 g (env:=e) rfl
  have y := Within.app Within.lam (idx 0 (num rank) (env:=e) rfl) Within.arg
  have w : Within resume e f (i+350) :=
    (Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam) x15 .lam) x14 .lam) x11 .lam) x10 .lam) x2 .lam) x9 .lam) x6 .lam) x5 .lam) x4 .lam) x3 .lam) y r).mono (by omega)
  exact ⟨_,_,_,_,w,c,hz,by dsimp only [a] at le; omega⟩

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.resume_run
