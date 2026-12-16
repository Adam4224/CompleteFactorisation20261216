module

public import BitYPrivateEllipticPrime
public import BitYMetadataRoots

@[expose] public section

/-! A counted elliptic scan pays every reached integer candidate.
Only a positive prime test reaches its binary logarithm and scalar chain. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStreaming (scan runPrime)
open GuardedEllipticStages (upper)
open BitYMetadata (log_counted rootFee)
open BitYArithmetic (primeCode prime_counted primePrice primePrice_bound)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def ellipticNext : T :=
  let old := T.fst .outer
  let count := T.fst old
  let r := T.fst (.snd old)
  let P := T.fst (.snd .arg)
  .branch (.fst .arg) (.app (.snd .outer) (.mk (.app predCode count) (.mk (.app succCode r) P))) .arg

noncomputable def ellipticScan : T :=
  let count := T.fst .arg
  let r := T.fst (.snd .arg)
  let P := T.snd (.snd .arg)
  let n := T.fst .outer
  let A := T.fst (.snd .outer)
  let U := T.fst (.snd (.snd .outer))
  let test := T.snd (.snd (.snd .outer))
  let repetitions := T.app (.app logCode r) U
  let onePrime := T.app (.mk (.literal primeLoop) (.mk n (.mk A r))) (.mk repetitions P)
  let stage := T.branch (.app test r) (pointOk P) onePrime
  .branch count (pointOk P) (.app (.lam ellipticNext) stage)

def ellipticScanInput {n : ℕ} (count r : ℕ) (P : RawPoint (ZMod n)) : T :=
  .pair (num count) (.pair (num r) (affineTree P))

def ellipticScanParams {n : ℕ} (A : ZMod n) (U : ℕ) (test : T) : T :=
  .pair (num n) (.pair (residue n A) (.pair (num U) test))

noncomputable def ellipticRound (n R U c : ℕ) : ℕ :=
  c+rootFee U.size+U.size*primeRound n R U.size+30*(R+1).size+180

theorem log_size (r U : ℕ) : Nat.log r U≤U.size := by
  by_cases small : r≤1
  · have zero : Nat.log r U=0 := Nat.log_eq_zero_iff.mpr (by omega)
    rw [zero]
    omega
  by_cases zero : U=0
  · subst U
    simp
  · have h : 1<r := by omega
    exact ((Nat.log_lt_iff_lt_pow h zero).mpr
      ((Nat.lt_size_self U).trans_le (Nat.pow_le_pow_left h _))).le

theorem prime_round_le {n r R e E : ℕ} (hr : r≤R) (he : e≤E) :
    primeRound n r e ≤ primeRound n R E := by
  have a := Nat.size_le_size hr
  have b := Nat.size_le_size he
  unfold primeRound multiplyPrice scalarLoopCost
  gcongr

private theorem elliptic_next_counted {n : ℕ} {A : ZMod n} {test : ℕ → Bool} {code : T} {y count r s : ℕ}
    (P : RawPoint (ZMod n)) (u : Result (RawPoint (ZMod n)))
    (later : ∀ Q, Within ellipticScan
      (.pair (ellipticScanInput count (r+1) Q) (.pair ellipticScan (ellipticScanParams A (upper y) code)))
      (resultTree affineTree (scan A test y count (r+1) Q)) s) :
    Within ellipticNext (.pair (resultTree affineTree u) (.pair ellipticNext
      (.pair (ellipticScanInput (count+1) r P) (.pair ellipticScan (ellipticScanParams A (upper y) code)))))
      (resultTree affineTree (u.bind (scan A test y count (r+1))))
      (s+15*(count+1).size+15*r.size+65) := by
  cases u with
  | factor d => exact (Within.yes Within.arg.left Within.arg).mono (by omega)
  | invalid => exact (Within.yes Within.arg.left Within.arg).mono (by omega)
  | ok Q =>
    let env := T.pair (resultTree affineTree (.ok Q)) (.pair ellipticNext
      (.pair (ellipticScanInput (count+1) r P) (.pair ellipticScan (ellipticScanParams A (upper y) code))))
    have c : Within (.fst (.fst .outer)) env (num (count+1)) 5 := Within.outer.left.left
    have p := pred_visit c
    rw [Nat.add_sub_cancel] at p
    have rRep : Within (.fst (.snd (.fst .outer))) env (num r) 6 := Within.outer.left.right.left
    have step := succ_apply rRep
    have self : Within (.snd .outer) env (.pair ellipticScan (ellipticScanParams A (upper y) code)) 4 :=
      Within.outer.right
    have QRep : Within (.fst (.snd .arg)) env (affineTree Q) 4 := Within.arg.right.left
    refine (Within.no Within.arg.left (Within.app self (Within.mk p (Within.mk step QRep)) (later Q))).mono ?_
    omega

theorem elliptic_scan_counted {n : ℕ} (big : 1<n) (A : ZMod n) (test : ℕ → Bool) (code : T) (y R c : ℕ)
    (tests : ∀ (r : ℕ), r≤R → Call code (num r) (.bit (test r)) c)
    (count r : ℕ) (last : r+count≤R) (P : RawPoint (ZMod n)) :
    Within ellipticScan (.pair (ellipticScanInput count r P) (.pair ellipticScan (ellipticScanParams A (upper y) code)))
      (resultTree affineTree (scan A test y count r P)) (count*ellipticRound n R (upper y) c+15) := by
  induction count generalizing r P with
  | zero =>
    let env := T.pair (ellipticScanInput 0 r P) (.pair ellipticScan (ellipticScanParams A (upper y) code))
    have count : Within (.fst .arg) env .nil 3 := num_zero ▸ Within.arg.left
    have point : Within (.snd (.snd .arg)) env (affineTree P) 4 := Within.arg.right.right
    exact (Within.no count (Within.mk Within.literal (Within.mk point Within.literal))).mono (by simp)
  | succ count ih =>
    let U := upper y
    let env := T.pair (ellipticScanInput (count+1) r P) (.pair ellipticScan (ellipticScanParams A U code))
    have ready : Within (.fst .arg) env (num (count+1)) 3 := Within.arg.left
    have rRep : Within (.fst (.snd .arg)) env (num r) 4 := Within.arg.right.left
    have pRep : Within (.snd (.snd .arg)) env (affineTree P) 4 := Within.arg.right.right
    have nRep : Within (.fst .outer) env (num n) 4 := Within.outer.left
    have aRep : Within (.fst (.snd .outer)) env (residue n A) 5 := Within.outer.right.left
    have uRep : Within (.fst (.snd (.snd .outer))) env (num U) 6 := Within.outer.right.right.left
    have testRep : Within (.snd (.snd (.snd .outer))) env code 6 := Within.outer.right.right.right
    have rLe : r≤R := by omega
    have yesno := (tests r rLe).run testRep rRep
    have later (Q : RawPoint (ZMod n)) := ih (r+1) (by omega) Q
    have cnt := Nat.size_le_size (show count+1≤R+1 by omega)
    have idx := Nat.size_le_size (show r≤R+1 by omega)
    rw [scan]
    cases hit : test r with
    | false =>
      rw [hit] at yesno
      have next := elliptic_next_counted P (.ok P) later
      refine (Within.positive ready (Nat.succ_pos count) (Within.app Within.lam
        (Within.no yesno (Within.mk (Within.literal (y := .nil))
          (Within.mk pRep (Within.literal (y := .nil))))) next)).mono ?_
      rw [Nat.add_mul,Nat.one_mul]
      unfold ellipticRound
      omega
    | true =>
      rw [hit] at yesno
      let e := Nat.log r U
      have reps := log_counted rRep uRep
      have fn := Within.mk (Within.literal (y := primeLoop)) (Within.mk nRep (Within.mk aRep rRep))
      have prime := Within.app fn (Within.mk reps pRep) (prime_loop_counted big A r e P)
      have stage := Within.yes (a := pointOk (.snd (.snd .arg))) yesno prime
      have next := elliptic_next_counted P (runPrime A r e P) later
      have freq : e*primeRound n r e≤U.size*primeRound n R U.size :=
        Nat.mul_le_mul (log_size r U) (prime_round_le rLe (log_size r U))
      have hBind : (runPrime A r e P).bind (scan A test y count (r+1)) =
          match runPrime A r e P with
          | .ok Q => scan A test y count (r+1) Q
          | .factor d => .factor d
          | .invalid => .invalid := by cases runPrime A r e P <;> rfl
      rw [ite_eq_left (rfl : true = true)]
      change Within ellipticScan env (resultTree affineTree (match runPrime A r e P with
        | .ok Q => scan A test y count (r+1) Q
        | .factor d => .factor d
        | .invalid => .invalid)) _
      rw [← hBind]
      refine (Within.positive ready (Nat.succ_pos count) (Within.app Within.lam stage next)).mono ?_
      rw [Nat.add_mul,Nat.one_mul]
      dsimp only [U,e] at *
      unfold ellipticRound at *
      omega

end BitYPrivate
