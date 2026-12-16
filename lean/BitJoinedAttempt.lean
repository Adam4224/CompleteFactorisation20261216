module

public import BitSeededSuccess
public import BitEpochCostPreliminary

@[expose] public section

/-! Astra 6.2. Run the native small-factor screen and the public rough
cursor on successive portions of one fair word. A preliminary divisor
is final. The lower bound allows the suffix length to depend on the
entire preliminary transcript. -/
noncomputable section
namespace BitJoinedAttempt
open Filter FairStoppedSuffix FairStoppedSuffix.Reader
open BitSeededSuccess (scoreRun)
open MainPrivateGenusLimit (squareMapCard)
open SmallFactorStreamedGuarantee (reads)
open scoped Classical Topology

def continueWith {N : ℕ} (post : List Bool → BitSeededFactor.Phase N)
    (answer : Option (SmallFactorBranch.Divisor N)) (tail : List Bool) : BitSeededFactor.Phase N :=
  match answer with
  | some d => some (some d,tail)
  | none => post tail

def run (k N : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C d : ℕ) (bits : List Bool) : BitSeededFactor.Phase N :=
  if pos : 0<N then
    (PrintedSmallFactorNativeStages.readInput rh grh N pos bits).bind fun z =>
      continueWith (BitPublicAttempt.run k N rh grh C d) z.1 z.2
  else some (none,bits)

/-- If every completed prefix has a lower bound on its suffix payoff, the
original fair law gives the prefix reader's mean of those lower bounds. -/
private theorem suffix_lower {α : Type*} (t : Reader α) (B L : ℕ) (p : α→ℝ)
    (pay : α→List Bool→ℝ) (enough : t.depth+B≤L)
    (each : ∀ a m,B≤m → p a≤uniform m (pay a)) :
    t.mean p≤uniform L (fun w=>match t.read w with
      | none=>0 | some (a,tail)=>pay a tail) := by
  induction t generalizing L with
  | done a => exact each a L (by simpa only [depth,Nat.zero_add] using enough)
  | draw l r hl hr =>
    cases L with
    | zero => simp [depth] at enough
    | succ L =>
      have room : max l.depth r.depth+1+B≤L+1 := enough
      have left := hl L (by omega)
      have right := hr L (by omega)
      exact div_le_div_of_nonneg_right (add_le_add left right) (by norm_num)

private theorem payoff {N : ℕ} (x : BitSeededFactor.Phase N) : 0≤scoreRun x := by
  rcases x with _|⟨_|_,_tail⟩ <;> norm_num [scoreRun,BitSeededFactor.success,AdaptiveClassDraw.score]

private theorem reader_run {N k C d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (bits : List Bool) :
    scoreRun (run k N rh grh C d bits) =
      match (PrintedSmallFactorCursor.reader rh grh N pos).read bits with
      | none => 0
      | some (a,tail) => scoreRun (continueWith (BitPublicAttempt.run k N rh grh C d) a tail) := by
  rw [run,dif_pos pos,PrintedSmallFactorNativeStages.actual,PrintedSmallFactorCursor.reader_eq]
  cases h : PrintedSmallFactorCursor.readInput rh grh N pos bits with
  | none => rfl
  | some z => cases z; rfl

private theorem joined_lower {N k C d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (p : Option (SmallFactorBranch.Divisor N)→ℝ) (B L : ℕ)
    (room : (PrintedSmallFactorCursor.reader rh grh N pos).depth+B≤L)
    (each : ∀ a m,B≤m → p a≤uniform m
      (fun tail=>scoreRun (continueWith (BitPublicAttempt.run k N rh grh C d) a tail))) :
    (PrintedSmallFactorCursor.reader rh grh N pos).mean p≤
      uniform L (fun w=>scoreRun (run k N rh grh C d w)) := by
  refine (suffix_lower _ B L p _ room each).trans_eq ?_
  apply congrArg (uniform L)
  funext w
  rw [reader_run rh grh pos]
  cases e : (PrintedSmallFactorCursor.reader rh grh N pos).read w with
  | none => rfl
  | some pair => cases pair; rfl

theorem preserves_rough {N k C d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) {p : ℝ} (cap : p≤1)
    (rough : ∃B : ℕ,∀L : ℕ,B≤L → p≤uniform L (fun w=>scoreRun (BitPublicAttempt.run k N rh grh C d w))) :
    ∃B : ℕ,∀L : ℕ,B≤L → p≤uniform L (fun w=>scoreRun (run k N rh grh C d w)) := by
  obtain ⟨B,lower⟩ := rough
  let pre := PrintedSmallFactorCursor.reader rh grh N pos
  refine ⟨pre.depth+B,fun L room=>?_⟩
  rw [←mean_const pre p]
  apply joined_lower rh grh pos (fun _=>p) B L room
  intro a m enough
  cases a with
  | none => exact lower m enough
  | some divisor =>
    change p≤uniform m (fun _=>1)
    rwa [uniform_const]

private theorem preliminary_mean {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) :
    (PrintedSmallFactorCursor.reader rh grh N pos).mean PrintedSmallFactorPreliminary.miss =
      uniform (PrintedSmallFactorPreliminary.wordBits N) (fun w=>PrintedSmallFactorPreliminary.miss
        ((PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind (fun z=>z.1))) := by
  let pre := PrintedSmallFactorCursor.reader rh grh N pos
  let b := PrintedSmallFactorPreliminary.wordBits N
  have law := uniform_suffix pre b 0 (PrintedSmallFactorCursor.depth rh grh N pos)
    (fun a _ => PrintedSmallFactorPreliminary.miss a)
  simp only [Nat.add_zero,uniform] at law
  rw [←law,PrintedSmallFactorNativeStages.actual,←PrintedSmallFactorCursor.reader_eq]
  apply le_antisymm <;> apply FairCursorLaw.uniform_mono <;> intro w hw
  all_goals
    obtain ⟨a,tail,seen⟩ := reads pre w
      ((PrintedSmallFactorCursor.depth rh grh N pos).trans (le_of_eq hw.symm))
    simp only [pre] at seen ⊢
    rw [seen]
    exact le_rfl

theorem preserves_preliminary {N k C d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (L : ℕ) (enough : PrintedSmallFactorPreliminary.wordBits N≤L) :
    1-uniform (PrintedSmallFactorPreliminary.wordBits N) (fun w=>PrintedSmallFactorPreliminary.miss
      ((PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind (fun z=>z.1))) ≤
      uniform L (fun w=>scoreRun (run k N rh grh C d w)) := by
  let pre := PrintedSmallFactorCursor.reader rh grh N pos
  rw [←preliminary_mean rh grh pos]
  let good : Option (SmallFactorBranch.Divisor N)→ℝ := fun a=>1-PrintedSmallFactorPreliminary.miss a
  have complement : pre.mean good=1-pre.mean PrintedSmallFactorPreliminary.miss := by
    have aux (t : Reader (Option (SmallFactorBranch.Divisor N))) :
        t.mean good=1-t.mean PrintedSmallFactorPreliminary.miss := by
      induction t with
      | done a => rfl
      | draw l r hl hr => simp only [mean,hl,hr];ring
    exact aux pre
  rw [←complement]
  have room : pre.depth+0≤L := by
    simpa only [Nat.add_zero] using (PrintedSmallFactorCursor.depth rh grh N pos).trans enough
  apply joined_lower rh grh pos good 0 L room
  intro a m _
  cases a with
  | some divisor => change 1-(0:ℝ)≤uniform m (fun _=>1);rw [uniform_const,sub_zero]
  | none =>
    change 1-(1:ℝ)≤uniform m (fun w=>scoreRun (BitPublicAttempt.run k N rh grh C d w))
    rw [sub_self,←uniform_const m 0]
    exact FairCursorLaw.uniform_mono _ _ _ (fun _ _=>payoff _)

private theorem quarter_debit (b : ℕ) (pos : 0<b) :
    2*(b:ℝ)/(2:ℝ)^(128*b) ≤ 1/4 := by
  have bit : (b:ℝ)≤(2:ℝ)^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have power : (2:ℝ)^(b+3)≤2^(128*b) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at power
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [bit,power]

/-- One and the same reference run on every composite. Both branches
receive fair suffixes of their actual reached lengths. -/
theorem reference {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fibres : CantorPointCountFibres.LPPPointCountFibres)
    {c cProbe : ℝ} (cp : 0<c) (models : FastEllipticTargetOnly.TargetTriples c)
    (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false →
    ∃B : ℕ,∀L : ℕ,B≤L →
      (if BitInput.admissible N then (41013/524288:ℝ)/(squareMapCard N:ℝ) else 3/4) ≤
        uniform L (fun w=>scoreRun (run k N rh grh C d w)) := by
  classical
  filter_upwards [BitSeededSuccess.«public» late rh grh fibres cp models probePos source,
    BitEpochCostPreliminary.native_miss_of_dispatcher rh grh
      (ProbeTowerCoarseRecognition.sharpDispatcher rh (CantorPointCountFibres.publishedFibres fibres)),
    eventually_gt_atTop (1:ℕ)]
      with N rough prelim nontrivial
  intro composite
  have pos : 0<N := by omega
  by_cases good : BitInput.admissible N
  · simp only [if_pos good]
    have np : ¬N.Prime := fun hp=>by
      have yes := (NativeLiteralPrimeTest.correct rh grh N).mpr hp
      simp [composite] at yes
    have kp : (1:ℝ)≤(squareMapCard N:ℝ) := by
      exact_mod_cast MainPrivateGenusLimit.squareMapCard_positive pos
    apply preserves_rough rh grh pos ((div_le_iff₀ (by linarith only [kp])).mpr (by linarith only [kp]))
    exact rough nontrivial good.1 good.2.1 good.2.2.1 np good.2.2.2 C d
  · simp only [if_neg good]
    refine ⟨PrintedSmallFactorPreliminary.wordBits N,fun L room=>?_⟩
    have loss := (prelim pos composite good).trans (quarter_debit N.size (Nat.size_pos.mpr pos))
    exact (show (3/4:ℝ)≤1-_ by linarith only [loss]).trans (preserves_preliminary rh grh pos L room)

end BitJoinedAttempt
set_option linter.hashCommand false in
#print axioms BitJoinedAttempt.preserves_rough
set_option linter.hashCommand false in
#print axioms BitJoinedAttempt.preserves_preliminary
set_option linter.hashCommand false in
#print axioms BitJoinedAttempt.reference
