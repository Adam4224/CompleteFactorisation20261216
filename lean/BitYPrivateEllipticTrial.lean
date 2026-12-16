module

public import BitYPrivateEllipticScan
public import BitYPrivateEllipticDraw
public import BitScreenArithmeticTrial
public import BitYPreReport

@[expose] public section

/-! Pay the discriminant guard, actual streaming scan and returned
divisor validation for one sampled coefficient triple. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre BitYFeasible
open GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStreaming (trialStream scan)
open GuardedEllipticStages (upper)
open ReachedFastTrialDraft (trialResult)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

structure CurveInput where
  n : ℕ
  big : 1<n
  z : FastEllipticBits.Triple n

def CurveInput.tree (s : CurveInput) : T := .pair (num s.n) (tripleVal s.z)
def CurveInput.width (s : CurveInput) : ℕ := s.n.size

def CurveInput.draw (s : CurveInput) : GuardedEllipticTrial.Draw (ZMod s.n) :=
  ⟨s.z.1.val,s.z.2.1.val,s.z.2.2.val⟩

theorem CurveInput.modulus : Modulus CurveInput.tree CurveInput.width CurveInput.n :=
  ⟨CurveInput.big,⟨Small.scale,Fast.input.left⟩⟩

private theorem triple_residue {n : ℕ} (big : 1<n) (j : Fin n) :
    num j.val=residue n (j.val : ZMod n) := by
  rw [residue_pos (by omega : 0<n),ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

theorem discriminant_fast :
    Fast CurveInput.tree CurveInput.width (fun s => resultTree T.bit (guardResult s.draw.curve.Δ)) := by
  let m := CurveInput.modulus
  have A : Coeff CurveInput.tree CurveInput.width CurveInput.n (fun s => s.draw.A) :=
    ⟨Fast.input.right.left.output_eq (fun s => triple_residue s.big s.z.1)⟩
  have x : Coeff CurveInput.tree CurveInput.width CurveInput.n (fun s => s.draw.x) :=
    ⟨Fast.input.right.right.left.output_eq (fun s => triple_residue s.big s.z.2.1)⟩
  have y : Coeff CurveInput.tree CurveInput.width CurveInput.n (fun s => s.draw.y) :=
    ⟨Fast.input.right.right.right.output_eq (fun s => triple_residue s.big s.z.2.2)⟩
  let B := coeff_sub m (coeff_sub m (Coeff.pow m y 2) (Coeff.pow m x 3)) (Coeff.mul m A x)
  let num16 := Coeff.neg m (Coeff.ofNat m (Num.const 16))
  let first := Coeff.mul m (Coeff.ofNat m (Num.const 4)) (Coeff.pow m A 3)
  let second := Coeff.mul m (Coeff.ofNat m (Num.const 27)) (Coeff.pow m B 2)
  refine (guard_fast m (Coeff.mul m num16 (Coeff.add m first second))).output_eq ?_
  intro s
  rw [BitScreenArithmetic.discriminant_value]
  rfl

noncomputable def discBody := BitYSeed.body discriminant_fast

def trialParams (n width U : ℕ) (test : T) : T := .pair (num n) (.pair (num width) (.pair (num U) test))

noncomputable def trialAfterDisc : T :=
  let tr := T.fst .outer
  let config := T.snd (.snd .outer)
  let n := T.fst config
  let A := T.fst tr
  let width := T.fst (.snd config)
  let payload := T.snd (.snd config)
  let Q := T.snd tr
  let called := T.app (.mk (.literal ellipticScan) (.mk n (.mk A payload)))
    (.mk (.app succCode width) (.mk (.literal .nil) Q))
  .branch (.fst .arg)
    (.branch (.fst (.snd .arg)) (.literal (.pair (.tag 2) .nil)) called)
    .arg

noncomputable def deterministicTrial : T :=
  let n := T.fst .outer
  let discr := T.app (.lam discBody) (.mk n .arg)
  .app (.mk (.literal reportBody) n) (.app (.lam trialAfterDisc) discr)

noncomputable def trialPrice (n width U fee : ℕ) : ℕ :=
  (n.size+2)^BitYSeed.exp discriminant_fast+(width+1)*ellipticRound n (width+1) U fee+
    reportCost n+350+15*width.size

private theorem checked_reported {n : ℕ} (r : Result (RawPoint (ZMod n))) :
    ReachedFastTrialDraft.checked r = BitCantorDenseTrial.reported n r := by
  cases r with
  | ok p => rfl
  | invalid => rfl
  | factor d =>
    by_cases h : proper n d <;> simp only [h,ReachedFastTrialDraft.checked,BitCantorDenseTrial.reported,
      dite_eq_left,dite_eq_right,not_false_eq_true]

private theorem affine_result_rep {n : ℕ} (r : Result (RawPoint (ZMod n))) :
    RResult (fun p t => t=affineTree p) r (resultTree affineTree r) := by
  cases r with
  | ok _ => exact ⟨rfl,rfl,trivial⟩
  | factor _ => exact ⟨rfl,rfl,trivial⟩
  | invalid => exact ⟨rfl,trivial⟩

open Classical in
theorem deterministic_trial_counted (s : CurveInput) (y width : ℕ) (test : ℕ → Bool) {fn : T} {fee : ℕ}
    (tests : ∀ r≤width+1, Call fn (num r) (.bit (test r)) fee) :
    letI : NeZero s.n := ⟨by have := s.big; omega⟩
    Within deterministicTrial (.pair (tripleVal s.z) (.pair deterministicTrial (trialParams s.n width (upper y) fn)))
      (reportedTree (trialResult (a := s.n) test y width (some s.z))) (trialPrice s.n width (upper y) fee) := by
  letI : NeZero s.n := ⟨by have := s.big; omega⟩
  let env := T.pair (tripleVal s.z) (.pair deterministicTrial (trialParams s.n width (upper y) fn))
  let t := s.draw
  have en : Within (.fst .outer) env (num s.n) 4 := Within.outer.left
  have arg : Within .arg env (tripleVal s.z) 2 := Within.arg
  have init := Within.app Within.lam (Within.mk en arg) (BitYSeed.priced discriminant_fast s (.pair discBody env))
  have report := Within.mk (Within.literal (y := reportBody)) en
  let result := trialStream test y width t
  have finish := report_counted (n := s.n) (affine_result_rep result)
  have resultEq : trialResult (a := s.n) test y width (some s.z)=BitCantorDenseTrial.reported s.n result := by
    change ReachedFastTrialDraft.checked
      (trialStream test y width (FastEllipticBits.drawEquiv s.n s.z)) = _
    exact checked_reported result
  rw [resultEq]
  let go := T.pair (resultTree T.bit (guardResult t.curve.Δ)) (.pair trialAfterDisc env)
  have top : Within .arg go (resultTree T.bit (guardResult t.curve.Δ)) 2 := Within.arg
  have next : Within trialAfterDisc go (resultTree affineTree result)
      ((width+1)*ellipticRound s.n (width+1) (upper y) fee+15*width.size+300) := by
    unfold result trialStream
    have init := top
    unfold guardResult at init
    cases hh : GenusTwoCompositeDraw.test t.curve.Δ with
    | factor d =>
      rw [hh] at init
      exact (Within.yes init.left init).mono (by omega)
    | zero =>
      rw [hh] at init
      exact (Within.no init.left (Within.no init.right.left Within.literal)).mono (by omega)
    | unit =>
      rw [hh] at init
      have nn : Within (.fst (.snd (.snd .outer))) go (num s.n) 6 := Within.outer.right.right.left
      have A : Within (.fst (.fst .outer)) go (residue s.n t.A) 5 := by
        change Within _ _ (residue s.n (s.z.1.val : ZMod s.n)) _
        rw [← triple_residue s.big s.z.1]
        exact Within.outer.left.left
      have P : Within (.snd (.fst .outer)) go (affineTree t.raw) 5 := by
        change Within _ _ (.pair (residue s.n (s.z.2.1.val : ZMod s.n)) (residue s.n (s.z.2.2.val : ZMod s.n))) _
        rw [←triple_residue s.big s.z.2.1,←triple_residue s.big s.z.2.2]
        exact Within.outer.left.right
      have config : Within (.snd (.snd (.snd (.snd .outer)))) go (.pair (num (upper y)) fn) 7 :=
        Within.outer.right.right.right.right
      have ww : Within (.fst (.snd (.snd (.snd .outer)))) go (num width) 7 :=
        Within.outer.right.right.right.left
      have run := elliptic_scan_counted s.big t.A test fn y (width+1) fee tests (width+1) 0 (by omega) t.raw
      have scan := Within.app (Within.mk (Within.literal (y := ellipticScan)) (Within.mk nn (Within.mk A config)))
        (Within.mk (succ_apply ww) (Within.mk (Within.literal (y := num 0)) P)) run
      refine (Within.no init.left (Within.yes init.right.left scan)).mono ?_
      omega
  have run := Within.app report (Within.app Within.lam init next) finish
  refine run.mono ?_
  unfold trialPrice CurveInput.width
  omega

end BitYPrivate
