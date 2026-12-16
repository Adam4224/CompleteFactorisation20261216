module

public import BitYPrivateEllipticScalar
public import BitYPreScan

@[expose] public section

/-! Repeated prime scalars carry a point and one binary counter.
Factor and invalid exits return directly without evaluating a new scalar. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStreaming (runPrime)
open GuardedEllipticStages (multiply)

set_option maxRecDepth 12000

def pointOk (P : T) : T := .mk (.literal .nil) (.mk P (.literal .nil))

def primeNext : T :=
  let old := T.fst .outer
  let counter := T.fst old
  let p := T.fst (.snd .arg)
  .branch (.fst .arg) (.app (.snd .outer) (.mk (.app predCode counter) p)) .arg

noncomputable def primeLoop : T :=
  let counter := T.fst .arg
  let p := T.snd .arg
  let n := T.fst .outer
  let A := T.fst (.snd .outer)
  let r := T.snd (.snd .outer)
  let input := T.mk r (.mk n (.mk A p))
  .branch counter (pointOk p)
    (.app (.lam primeNext) (.app (.literal (.pair multiplyBody .nil)) input))

def primeParams {n : ℕ} (A : ZMod n) (r : ℕ) : T :=
  .pair (num n) (.pair (residue n A) (num r))

def primeInput {n : ℕ} (e : ℕ) (P : RawPoint (ZMod n)) : T := .pair (num e) (affineTree P)

noncomputable def primeRound (n r e : ℕ) : ℕ := multiplyPrice n r+15*e.size+100

theorem prime_loop_counted {n : ℕ} (big : 1<n) (A : ZMod n) (r e : ℕ) (P : RawPoint (ZMod n)) :
    Within primeLoop (.pair (primeInput e P) (.pair primeLoop (primeParams A r)))
      (resultTree affineTree (runPrime A r e P)) (e*primeRound n r e+15) := by
  induction e generalizing P with
  | zero =>
    let env := T.pair (primeInput 0 P) (.pair primeLoop (primeParams A r))
    have ready : Within (.fst .arg) env (num 0) 3 := Within.arg.left
    have p : Within (.snd .arg) env (affineTree P) 3 := Within.arg.right
    rw [num_zero] at ready
    exact (Within.no ready (Within.mk Within.literal (Within.mk p Within.literal))).mono (by simp)
  | succ e ih =>
    let env := T.pair (primeInput (e+1) P) (.pair primeLoop (primeParams A r))
    have ready : Within (.fst .arg) env (num (e+1)) 3 := Within.arg.left
    have p : Within (.snd .arg) env (affineTree P) 3 := Within.arg.right
    have nRep : Within (.fst .outer) env (num n) 4 := Within.outer.left
    have aRep : Within (.fst (.snd .outer)) env (residue n A) 5 := Within.outer.right.left
    have rRep : Within (.snd (.snd .outer)) env (num r) 5 := Within.outer.right.right
    have ran := (multiply_call big A P r).run Within.literal
      (Within.mk rRep (Within.mk nRep (Within.mk aRep p)))
    have oldCost : e*primeRound n r e≤e*primeRound n r (e+1) := by
      have size := Nat.size_le_size (Nat.le_succ e)
      unfold primeRound
      gcongr
    rw [runPrime]
    cases out : multiply A P r with
    | factor d =>
      rw [out] at ran
      refine (Within.positive ready (Nat.succ_pos e) (Within.app Within.lam ran
        (Within.yes Within.arg.left Within.arg))).mono ?_
      rw [Nat.add_mul,Nat.one_mul]
      unfold primeRound
      omega
    | invalid =>
      rw [out] at ran
      refine (Within.positive ready (Nat.succ_pos e) (Within.app Within.lam ran
        (Within.yes Within.arg.left Within.arg))).mono ?_
      rw [Nat.add_mul,Nat.one_mul]
      unfold primeRound
      omega
    | ok Q =>
      rw [out] at ran
      let next := T.pair (resultTree affineTree (.ok Q)) (.pair primeNext env)
      have c : Within (.fst (.fst .outer)) next (num (e+1)) 5 := Within.outer.left.left
      have pred := pred_visit c
      rw [Nat.add_sub_cancel] at pred
      have self : Within (.snd .outer) next (.pair primeLoop (primeParams A r)) 4 := Within.outer.right
      have point : Within (.fst (.snd .arg)) next (affineTree Q) 4 := Within.arg.right.left
      have tag : Within (.fst .arg) next .nil 3 := Within.arg.left
      have nextRun := Within.app self (Within.mk pred point) (ih Q)
      refine (Within.positive ready (Nat.succ_pos e) (Within.app Within.lam ran
        (Within.no tag nextRun))).mono ?_
      rw [Nat.add_mul,Nat.one_mul]
      unfold primeRound at oldCost ⊢
      omega

end BitYPrivate
