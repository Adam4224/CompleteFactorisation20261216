module

public import BitTapeTreeStep
public import BitYPreEntryCost

@[expose] public section

/-! Deterministic preliminary setup. The fixed power scan and schedule
are the ones already counted by the bit-level preliminary. -/
noncomputable section
namespace BitTape.PrePrologue
open BitXCode BitYCost
open BitXCursor.Heap (inputCode)

def divisor (N : ℕ) : ℕ :=
  (SmallFactorPreparation.power N).elim 0 SmallFactorPreparation.Power.base

def bound (N : ℕ) : ℕ := GuardedCantorRecognition.cutoff (BitDirectJoinedPaidAttempt.cutoff N)

def payload (N : ℕ) : T := .pair (num N) (num (bound N))

def trials (N : ℕ) : ℕ := PrintedSmallFactorPreliminary.trials N

theorem divisor_le (N : ℕ) : divisor N≤N := by
  unfold divisor
  cases SmallFactorPreparation.power N with
  | none => exact Nat.zero_le _
  | some w => exact w.base_lt.le

theorem divisor_proper (N : ℕ) (nonzero : divisor N≠0) :
    GuardedCantorArithmetic.proper N (divisor N) := by
  cases h : SmallFactorPreparation.power N with
  | none => exact (nonzero (by simp [divisor,h])).elim
  | some w =>
    simp only [divisor,h,Option.elim_some]
    change 1<w.base ∧ w.base<N ∧ w.base∣N
    have hd : w.base∣w.base^w.exponent := dvd_pow_self _ (by have h:=w.exponent_ge; omega)
    rw [w.eqn] at hd
    exact ⟨by have h:=w.base_ge; omega,w.base_lt,hd⟩

theorem divisor_zero (N : ℕ) : divisor N=0 ↔ SmallFactorPreparation.power N=none := by
  unfold divisor
  cases SmallFactorPreparation.power N with
  | none => simp
  | some w =>
    have h := w.base_ge
    simp
    omega

def powerReturn : T :=
  .mk (.branch .arg (.literal (num 0)) (.fst (.fst .arg))) (.literal (num 0))

noncomputable def powerCode : T := .app (.lam powerReturn) (.app YPrograms.code.SmallFactorPreparation.power (.fst .env))

def powerVisits (N : ℕ) : ℕ := BitYPre.powerSearchCost N.size+16

theorem power_counted (N : ℕ) :
    Within powerCode (inputCode N 0 []) (.pair (num (divisor N)) (num 0)) (powerVisits N) := by
  let env := inputCode N 0 []
  have nRep : Within (.fst .env) env (num N) 2 := Within.env.left
  have power : Within (.app YPrograms.code.SmallFactorPreparation.power (.fst .env)) env
      (BitYPre.optionTree ((SmallFactorPreparation.power N).map BitYPre.powerTree)) (2+BitYPre.powerSearchCost N.size) := by
    simpa only [BitYPre.powerSearchCost,Nat.add_assoc] using BitYPre.first_power_counted nRep
  cases h : SmallFactorPreparation.power N with
  | none =>
    rw [h] at power
    have ret : Within powerReturn (TreeIO.frame powerReturn .nil env) (.pair (num 0) (num 0)) 6 :=
      Within.mk (Within.no (i:=2) Within.arg Within.literal) Within.literal
    change Within powerCode env (.pair (num (divisor N)) (num 0)) (powerVisits N)
    simp only [powerCode,powerVisits,divisor,h,Option.elim_none]
    exact (Within.app Within.lam power ret).mono (by omega)
  | some w =>
    rw [h] at power
    let frame := TreeIO.frame powerReturn (.pair (BitYPre.powerTree w) .nil) env
    have a : Within .arg frame (.pair (BitYPre.powerTree w) .nil) 2 := Within.arg
    have d : Within (.fst (.fst .arg)) frame (num w.base) 4 := a.left.left
    have ret : Within powerReturn frame (.pair (num w.base) (num 0)) 9 :=
      Within.mk (Within.yes a d) Within.literal
    simp only [powerCode,powerVisits,divisor,h,Option.elim_some]
    exact (Within.app Within.lam power ret).mono (by omega)

def scheduleReturn : T :=
  .mk (.app (.literal (.pair TreeIO.write .nil))
    (.mk (.mk (.fst .outer) (.fst (.snd .arg))) (.literal .nil))) (.snd (.snd .arg))

noncomputable def scheduleCode : T :=
  .app (.lam scheduleReturn) (.app (.lam (BitYSeed.body BitYPre.pre_schedule_fast)) (.fst .env))

def scheduleVisits (N : ℕ) : ℕ :=
  (N.size+2)^BitYSeed.exp BitYPre.pre_schedule_fast+40*TreeIO.width (payload N)+32

theorem trial_eq {N : ℕ} (pos : 0<N) :
    SmallPart.trials (GuardedCantorRecognition.cutoffBits (BitDirectJoinedPaidAttempt.cutoff N)) N.size =
      trials N := by
  rw [BitDirectJoinedPaidAttempt.cutoff_eq pos]
  rfl

theorem schedule_counted {N : ℕ} (pos : 0<N) :
    Within scheduleCode (inputCode N 0 []) (.pair (num (TreeIO.token (payload N))) (num (trials N)))
      (scheduleVisits N) := by
  let e := inputCode N 0 []
  let code := BitYSeed.body BitYPre.pre_schedule_fast
  let visits := (N.size+2)^BitYSeed.exp BitYPre.pre_schedule_fast
  let data := BitYPre.preSchedule N
  let s := TreeIO.frame scheduleReturn data e
  have nRep : Within (.fst .env) e (num N) 2 := Within.env.left
  have schedule : Within (.app (.lam code) (.fst .env)) e data (visits+4) := by
    have g := Within.app Within.lam nRep (BitYSeed.priced BitYPre.pre_schedule_fast N (.pair code e))
    exact g.mono (by dsimp only [visits]; omega)
  have h : Within .arg s data 2 := Within.arg
  have original : Within (.fst .outer) s (num N) 4 := Within.outer.left
  have zRep : Within (.fst (.snd .arg)) s (num (bound N)) 4 := h.right.left
  have tRep : Within (.snd (.snd .arg)) s (num (trials N)) 4 := by
    have x := h.right.right
    change Within _ _ (num (SmallPart.trials
      (GuardedCantorRecognition.cutoffBits (BitDirectJoinedPaidAttempt.cutoff N)) N.size)) _ at x
    rwa [trial_eq pos] at x
  have encoded := TreeIO.writes (payload N) [] .nil
  rw [List.append_nil] at encoded
  have arg : Within (.mk (.mk (.fst .outer) (.fst (.snd .arg))) (.literal .nil)) s
      (.pair (payload N) (.bits [])) 11 := Within.mk (Within.mk original zRep) Within.literal
  have out := Within.mk (Within.app Within.literal arg encoded) tRep
  rw [←TreeIO.number] at out
  change Within scheduleCode e _ _
  exact (Within.app Within.lam schedule out).mono (by unfold scheduleVisits; dsimp only [visits]; omega)

end BitTape.PrePrologue
#print axioms BitTape.PrePrologue.power_counted
#print axioms BitTape.PrePrologue.schedule_counted
