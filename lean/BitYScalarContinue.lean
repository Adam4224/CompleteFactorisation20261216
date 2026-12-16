module

public import BitYScalarAdapter
public import BitYScalarCheck
public import BitYBackendRate

@[expose] public section

/-! A complete scalar continuation after the archive has returned a
residue and the selected absolute indices have been sorted. -/
namespace BitYScalar

open BitXCode BitYCost BitYFeasible BitYPre
open PrivateChronological (Row)
open BitPublicFinalClock (foldRun)
open NativeMixedLedger (Archive Family)
open LiteralPublicFactorJoin (Factor)
open LiteralSelectedRows (pickRows absolute)

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

structure CheckArgs where
  N : ℕ
  nz : NeZero N
  A : ℕ
  paid : ℕ
  r : ZMod N
  z : ZMod N

def CheckArgs.input (q : CheckArgs) : T :=
  .pair (num q.N) (.pair (num q.A) (.pair (num q.paid) (.pair (residue q.N q.r) (residue q.N q.z))))

def CheckArgs.width (q : CheckArgs) := q.N.size+q.A.size+q.paid.size

def CheckArgs.output (q : CheckArgs) : T :=
  letI := q.nz
  checkTree q.A q.paid q.r q.z

theorem CheckArgs.fast : Fast CheckArgs.input CheckArgs.width CheckArgs.output := by
  let e := CheckArgs.input
  let w := CheckArgs.width
  have i : Fast e w CheckArgs.input := .input
  have n : Num e w CheckArgs.N :=
    ⟨Small.scale.mono (fun q => by unfold w CheckArgs.width; omega),i.left⟩
  have a : Num e w CheckArgs.A :=
    ⟨Small.scale.mono (fun q => by unfold w CheckArgs.width; omega),i.right.left⟩
  have b : Num e w CheckArgs.paid :=
    ⟨Small.scale.mono (fun q => by unfold w CheckArgs.width; omega),i.right.right.left⟩
  have r : Fast e w (fun q => residue q.N q.r) := i.right.right.right.left
  have z : Fast e w (fun q => residue q.N q.z) := i.right.right.right.right
  exact check_fast (fun q => Nat.pos_of_ne_zero q.nz.out) n a b r z

def checkCore := BitYSeed.body CheckArgs.fast
def checkExp := BitYSeed.exp CheckArgs.fast

theorem check_core (q : CheckArgs) (ρ : T) :
    Within checkCore (.pair q.input ρ) q.output ((q.width+2)^checkExp) :=
  BitYSeed.priced CheckArgs.fast q ρ

def continuationInput {N : ℕ} (A start prior : ℕ) (z : ZMod N) (is rs : T) : T :=
  .pair (num N) (.pair (num A) (.pair (num start) (.pair (num prior) (.pair (residue N z) (.pair is rs)))))

def readPrior (p : T) := T.fst (.snd (.snd (.snd p)))
def readPublic (p : T) := T.fst (.snd (.snd (.snd (.snd p))))

def continueResume : T :=
  let input := T.fst .outer
  let known := T.app (.app addCode (readPrior input)) (.snd .arg)
  let publicValue := readPublic input
  let scalarValue := T.fst (.fst .arg)
  let payload := T.mk (.fst input) (.mk (.fst (.snd input))
    (.mk known (.mk scalarValue publicValue)))
  .branch (.fst .arg) (.mk (.literal .nil) known) (.app (.lam checkCore) payload)

def continueCode : T :=
  let input := T.arg
  let listPair := T.snd (.snd (.snd (.snd (.snd input))))
  .app (.lam continueResume) (app5 foldCode (.fst input) (.fst (.snd input))
    (.fst (.snd (.snd input))) (.fst listPair) (.snd listPair))

def continueTree {N : ℕ} [NeZero N] (A start prior : ℕ) (z : ZMod N)
    (is : List ℕ) (rs : List (ℕ×Row N)) : T :=
  let f := foldRun A start is rs
  let paid := prior+f.2
  match f.1 with
  | none => .pair .nil (num paid)
  | some r => checkTree A paid r z

def continueTailCost (N A prior debit : ℕ) :=
  15*prior.size + 64*debit.size + (N.size+A.size+(prior+debit).size+2)^checkExp + 500

theorem resume_counted {N : ℕ} [nz : NeZero N] (A start prior debit : ℕ)
    (z : ZMod N) (is rs ρ : T) (v : Option (ZMod N)) :
    let env := T.pair (T.pair (optionTree (residue N) v) (num debit))
      (.pair continueResume (.pair (continuationInput A start prior z is rs) ρ))
    Within continueResume env
      (match v with
      | none => .pair .nil (num (prior+debit))
      | some r => checkTree A (prior+debit) r z)
      (continueTailCost N A prior debit) := by
  let root := continuationInput A start prior z is rs
  let env (v : Option (ZMod N)) := T.pair (T.pair (optionTree (residue N) v) (num debit))
    (.pair continueResume (.pair root ρ))
  cases v with
  | none =>
    have prev : Within (readPrior (.fst .outer)) (env none) (num prior) 8 :=
      Within.outer.left.right.right.right.left
    have amount : Within (.snd .arg) (env none) (num debit) 3 := Within.arg.right
    refine (Within.no Within.arg.left (Within.mk Within.literal (add_apply prev amount))).mono ?_
    unfold continueTailCost
    omega
  | some r =>
    let e := env (some r)
    let q : CheckArgs := ⟨N,nz,A,prior+debit,r,z⟩
    have n : Within (.fst (.fst .outer)) e (num N) 5 := Within.outer.left.left
    have a : Within (.fst (.snd (.fst .outer))) e (num A) 6 := Within.outer.left.right.left
    have zed : Within (readPublic (.fst .outer)) e (residue N z) 9 :=
      Within.outer.left.right.right.right.right.left
    have scalar : Within (.fst (.fst .arg)) e (residue N r) 4 := Within.arg.left.left
    have prev : Within (readPrior (.fst .outer)) e (num prior) 8 :=
      Within.outer.left.right.right.right.left
    have amount : Within (.snd .arg) e (num debit) 3 := Within.arg.right
    have input := Within.mk n (Within.mk a (Within.mk (add_apply prev amount) (Within.mk scalar zed)))
    have run := Within.app Within.lam input (check_core q (.pair checkCore e))
    refine (Within.yes Within.arg.left run).mono ?_
    unfold continueTailCost
    simp only [q,CheckArgs.width]
    omega

theorem continuation_counted {N : ℕ} [nz : NeZero N] {A start prior W : ℕ}
    (z : ZMod N) {ids : List ℕ} {rows : List (ℕ×Row N)} {is rs : T}
    (hi : RL RN ids is) (hr : RScalarRows N rows rs)
    (wi : ∀ q∈ids, q.size≤W) (wr : ∀ q∈rows, q.1.size≤W) (ρ : T) :
    Within continueCode (.pair (continuationInput A start prior z is rs) ρ)
      (continueTree A start prior z ids rows)
      (foldPrice N A start ids.length rows.length W + continueTailCost N A prior (foldRun A start ids rows).2 + 120) := by
  let env := T.pair (continuationInput A start prior z is rs) ρ
  have hn : Within (.fst .arg) env (num N) 3 := Within.arg.left
  have ha : Within (.fst (.snd .arg)) env (num A) 4 := Within.arg.right.left
  have hb : Within (.fst (.snd (.snd .arg))) env (num start) 5 := Within.arg.right.right.left
  have hx : Within (.fst (.snd (.snd (.snd (.snd (.snd .arg)))))) env is 8 :=
    Within.arg.right.right.right.right.right.left
  have hy : Within (.snd (.snd (.snd (.snd (.snd (.snd .arg)))))) env rs 8 :=
    Within.arg.right.right.right.right.right.right
  have f := fold_app (Nat.pos_of_ne_zero nz.out) hn ha hb hx hy hi hr wi wr
  have tail := resume_counted A start prior (foldRun A start ids rows).2 z is rs ρ
    (foldRun A start ids rows).1
  exact (Within.app Within.lam f tail).mono (by omega)

def finishTree {N : ℕ} (r : Option (Factor N) × ℕ) : T :=
  .pair (optionTree (fun f : Factor N => num f.val) r.1) (num r.2)

theorem continue_source {N raw k : ℕ} [NeZero N] (A start : ℕ)
    (archive : Archive raw k) (F : Family N k) (rows : List (ℕ×Row N))
    (payload : List (ℕ×ZMod 2)) (z : ZMod N)
    (h : (BitPublicBackendClock.runRows A archive F (pickRows archive payload)).1 = .row z) :
    let ids := pickRows archive payload
    let rowCount := archive.privateRows.length+archive.pivotRows.length+1
    let first := 64*(A+1)*(rowCount+payload.length+1)
    let sel := 128*(A+1)*(ids.length+1)*(rowCount+1)
    let publicFee := (BitPublicBackendClock.runRows A archive F ids).2
    finishTree (BitPublicFinalClock.finish A archive F start rows payload) =
      continueTree A start (first+publicFee+sel) z (absolute archive ids) rows := by
  dsimp only
  unfold finishTree BitPublicFinalClock.finish continueTree
  dsimp only
  rw [h]
  let f := foldRun A start (absolute archive (pickRows archive payload)) rows
  cases got : f.1 with
  | none =>
    simp only [show (foldRun A start (absolute archive (pickRows archive payload)) rows).1 = none from got,
      optionTree]
    congr 2
    ac_rfl
  | some r =>
    simp only [show (foldRun A start (absolute archive (pickRows archive payload)) rows).1 = some r from got,
      checkTree]
    by_cases eq : r^2=z^2
    · simp only [ite_eq_left eq,compareTree,T.left]
      congr 2
      ac_rfl
    · simp only [ite_eq_right eq,optionTree]
      congr 2
      ac_rfl

theorem continue_tail_rate {X : ℕ→Type} {A prior debit : BitYBackend.Cost X}
    (a : BitYBackend.Rate 0 (fun N x => (A N x).size))
    (p : BitYBackend.Rate 0 (fun N x => (prior N x).size))
    (d : BitYBackend.Rate 0 (fun N x => (debit N x).size)) :
    BitYBackend.Rate 0 (fun N x => continueTailCost N (A N x) (prior N x) (debit N x)) := by
  have c := BitYBackend.Rate.c (X:=X)
  have s := ((p.add d).add (c 1)).mono
    (g:=fun N x => (prior N x+debit N x).size)
    (Filter.Eventually.of_forall (fun N x => (BitYArithmetic.size_add (prior N x) (debit N x)).trans
      (Nat.add_le_add_right (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) _)))
  have branch := (((BitYBackend.Rate.bits.add a).add s).add (c 2)).pow checkExp
  exact ((((c 15).left p).add ((c 64).left d)).add branch).add (c 500)

end
end BitYScalar

#print axioms BitYScalar.continuation_counted
#print axioms BitYScalar.continue_source
