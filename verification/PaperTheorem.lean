module

public import BitTapeSharpVerified
public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

/-! The observable statement in §1 of the manuscript, for the concrete
physical machine, with the manuscript's primitive-character hypothesis. -/
noncomputable section

namespace PaperTheorem

open BitTape BitGenusDirichletGRHImport MeasureTheory Filter
open scoped ENNReal BigOperators

set_option maxRecDepth 24000
set_option synthInstance.maxSize 200000
set_option maxHeartbeats 4500000

/-- The critical-strip formulation of GRH for primitive nonprincipal
Dirichlet characters. The Riemann hypothesis is a separate hypothesis. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
    χ.IsPrimitive → χ ≠ 1 → 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / (2 : ℕ)

private theorem euler_factor_ne_zero {p : ℕ} (hp : p.Prime)
    {s a : ℂ} (hs : 0 < s.re) (ha : ‖a‖ ≤ 1) :
    1 - a * (p : ℂ) ^ (-s) ≠ 0 := by
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hmul : ‖a * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hpow
  intro h
  have eq := (sub_eq_zero.mp h).symm
  exact (ne_of_lt hmul) (by rw [eq, norm_one])

/-- Over the open critical strip, passing to the primitive character
removes only nonzero Euler factors. Principal characters reduce to zeta. -/
theorem allCharacters (rh : RiemannHypothesis) (grh : PrimitiveDirichletGRH) :
    DirichletLZerosOnLine := by
  intro m hm χ s hs₀ hs₁ hz
  have sNeOne : s ≠ 1 := by
    intro h
    subst s
    simp at hs₁
  by_cases principal : χ = 1
  · subst χ
    change DirichletCharacter.LFunctionTrivChar m s = 0 at hz
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta sNeOne] at hz
    have hprod : ∏ p ∈ m.primeFactors, (1 - (p : ℂ) ^ (-s)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      simpa only [one_mul] using
        euler_factor_ne_zero (Nat.prime_of_mem_primeFactors hp) hs₀ (a := 1) (by simp)
    apply (zetaStatement.mp rh) s ((mul_eq_zero.mp hz).resolve_left hprod) _ sNeOne
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re] at hs₀
    have := Nat.cast_nonneg (α := ℝ) n
    nlinarith
  · let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have primNonprincipal : χ.primitiveCharacter ≠ 1 := by
      intro h
      apply principal
      rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
    rw [← χ.changeLevel_primitiveCharacter,
      DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
        (.inl primNonprincipal)] at hz
    have hprod : ∏ p ∈ m.primeFactors,
        (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact euler_factor_ne_zero (Nat.prime_of_mem_primeFactors hp) hs₀
        (χ.primitiveCharacter.norm_le_one p)
    exact grh χ.conductor χ.primitiveCharacter s χ.primitiveCharacter_isPrimitive
      primNonprincipal hs₀ hs₁ ((mul_eq_zero.mp hz).resolve_right hprod)

theorem rightOfHalf (h : DirichletLZerosOnLine) :
    DirichletLNonvanishingRightOfHalf := by
  intro m hm χ s hs hχs
  by_cases h₁ : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re hχs h₁
  · intro hz
    exact (ne_of_gt hs) (h m χ s (by linarith) (lt_of_not_ge h₁) hz)

theorem dirichletAssumptions_iff (rh : RiemannHypothesis) :
    PrimitiveDirichletGRH ↔ DirichletLNonvanishingRightOfHalf ∧ DirichletLZerosOnLine := by
  constructor
  · intro grh
    have zeros := allCharacters rh grh
    exact ⟨rightOfHalf zeros, zeros⟩
  · intro h m hm χ s _ _ hs₀ hs₁ hz
    exact h.2 m χ s hs₀ hs₁ hz

abbrev program := DFS.program BitTapeSharpVerified.splitter
abbrev TapeIndex := Bool ⊕ program.Aux
abbrev ControlState := Control TapeIndex Cell program.PC
abbrev Config := State TapeIndex Cell ControlState
abbrev controller : Machine TapeIndex Cell ControlState := BitTapeSharpVerified.machine

/-- Heads start on the first nonblank input digit and on blank cells
on the output and work tapes. The first coin has index zero. -/
def start (N : ℕ) : Config :=
  ⟨.inl program.start, fun i => match i with
    | .inl false => load (bits (BitXHeap.encode N.size N))
    | .inl true => load []
    | .inr _ => load [], 0⟩

def FirstHalt (N : ℕ) (w : Stream) (t : ℕ) : Prop :=
  controller.stop ((controller.next w)^[t] (start N)).control = true ∧
    ∀ u < t, controller.stop ((controller.next w)^[u] (start N)).control = false

def Answer (N : ℕ) (y : Config) : Prop :=
  ∃ ps : List ℕ, ps.prod = N ∧ (∀ q ∈ ps, Nat.Prime q) ∧
    y.tapes (.inl false) = load (bits (BitXHeap.encode N.size N)) ∧
    y.tapes (.inl true) = load (bits (BitZOutput.write ps)) ∧
    (∀ a, y.tapes (.inr a) = load []) ∧
    BitZOutput.decode (BitZOutput.write ps) = some ps

/-- The measurable time through the first physical halt, with time
infinite on streams that never halt. -/
def time (N : ℕ) : Stream → ℝ≥0∞ := controller.elapsed (start N)

def expectedTime (N : ℕ) : ℝ :=
  ∫ w, (time N w).toReal ∂BitZFair.law

def scale (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ (1/3 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ ((2 : ℕ)/3 : ℝ)

private theorem start_eq (N : ℕ) : start N = DFS.initial BitTapeSharpVerified.splitter N 0 := by
  unfold start DFS.initial DFS.enterAt enter
  congr 1
  funext i
  rcases i with (_ | _) | _
  all_goals rfl

private theorem mean_eq (rh : RiemannHypothesis) (grh : PrimitiveDirichletGRH)
    {N : ℕ} (hN : 1 < N) :
    expectedTime N = DFS.mean BitTapeSharpVerified.splitter 0 N := by
  have zeros := allCharacters rh grh
  have h := (BitTapeSharpVerified.complete rh (rightOfHalf zeros) zeros).time N 0 hN
  have m : Measurable (time N) := controller.elapsed_measurable (start N)
  have finite : (∫⁻ w, time N w ∂BitZFair.law) ≠ ∞ := by
    simpa only [time, start_eq, controller, BitTapeSharpVerified.machine, Machine.expected] using h.1
  rw [expectedTime, integral_toReal m.aemeasurable (ae_lt_top m finite)]
  simp only [time, start_eq, controller, BitTapeSharpVerified.machine, DFS.mean, Machine.expected]

/-- Fixed-input Las Vegas factorisation under the paper's two
hypotheses, with the printed leading coefficient. The same concrete
machine handles every input. The limsup covers all natural inputs. -/
theorem complete (rh : RiemannHypothesis) (grh : PrimitiveDirichletGRH) :
    Finite TapeIndex ∧ Finite (Option Cell) ∧ Finite ControlState ∧
    (∀ N : ℕ, 1 < N →
      Measurable (time N) ∧
      (∫⁻ w, time N w ∂BitZFair.law) < ∞ ∧
      Integrable (fun w => (time N w).toReal) BitZFair.law ∧
      1 ≤ expectedTime N ∧
      (∀ w t, FirstHalt N w t → time N w = t ∧
        Answer N ((controller.next w)^[t] (start N))) ∧
      (∀ w, (¬ ∃ t, FirstHalt N w t) → time N w = ∞) ∧
      (∀ᵐ w ∂BitZFair.law, ∃ t, FirstHalt N w t ∧
        Answer N ((controller.next w)^[t] (start N)))) ∧
    limsup (fun N : ℕ => Real.log (max 1 (expectedTime N)) / scale N) atTop
      ≤ (64/9 : ℝ) ^ (1/3 : ℝ) := by
  have zeros := allCharacters rh grh
  have cert := BitTapeSharpVerified.complete rh (rightOfHalf zeros) zeros
  refine ⟨cert.finite.1, inferInstance, cert.finite.2.2, ?_, ?_⟩
  · intro N hN
    have m : Measurable (time N) := controller.elapsed_measurable (start N)
    have fin : (∫⁻ w, time N w ∂BitZFair.law) ≠ ∞ := by
      simpa only [time, start_eq, controller, BitTapeSharpVerified.machine, Machine.expected]
        using (cert.time N 0 hN).1
    refine ⟨m, lt_top_iff_ne_top.mpr fin, integrable_toReal_of_lintegral_ne_top
      m.aemeasurable fin, ?_, ?_, ?_, ?_⟩
    · rw [mean_eq rh grh hN]
      exact (cert.time N 0 hN).2
    · intro w t first
      refine ⟨controller.elapsed_eq (start N) first.1 first.2, ?_⟩
      have halt : controller.Halts w (start N) ((controller.next w)^[t] (start N)) t :=
        ⟨first.1, t, le_rfl, rfl, first.2⟩
      rw [start_eq] at halt ⊢
      exact cert.every N 0 hN _ _ _ halt
    · intro w no
      apply top_le_iff.mp
      by_contra! h
      have hit := (controller.elapsed_finite (start N) w).mp h
      exact no ⟨Nat.find hit, Nat.find_spec hit, fun u hu =>
        Bool.eq_false_iff.mpr (Nat.find_min hit hu)⟩
    · filter_upwards [cert.returns N 0 hN] with w hw
      obtain ⟨y,k,stop,tape⟩ := hw
      obtain ⟨done,t,_,rfl,early⟩ := stop
      rw [← start_eq] at done early tape
      exact ⟨t, ⟨done,early⟩, tape⟩
  · convert cert.bound 0 using 1
    apply Filter.limsup_congr
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    rw [mean_eq rh grh hN, max_eq_right (cert.time N 0 hN).2]
    rfl

private theorem growthFromWins {P : Engine}
    (pr : ∀ N, NativeLiteralPrimeTest.test N = true ↔ Nat.Prime N) (win : P.Wins) :
    DFS.Total (Node.block P) ∧
      DFS.Growth (Node.block P) ((P.gate.depth : ℝ) * (64/9 : ℝ) ^ (1/3 : ℝ)) := by
  refine DFS.charge_general (q := Panel.probability P) P.gate.positive
    (fun N hN => Panel.positive P hN (pr N)) (Node.cost P pr)
    (fun N hN t => Panel.prob_prime P (Nat.zero_lt_of_lt hN) t) ?_
  apply win.mono
  intro k hk
  refine ⟨hk.1, ?_⟩
  filter_upwards [hk.2] with N hn
  intro hN composite gt lt
  obtain ⟨x, pos, hit, allowance⟩ := hn hN composite
  refine ⟨x, pos, allowance, le_trans ?_ (Panel.selected P (Nat.zero_lt_of_lt hN) composite gt lt)⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hit (by positivity)) (by positivity)

open BitTape.PreHit.Main in
private theorem machineGrowth (rh : RiemannHypothesis) (grh : PrimitiveDirichletGRH) :
    DFS.Total BitTapeSharpVerified.splitter ∧
      DFS.Growth BitTapeSharpVerified.splitter ((64/9 : ℝ) ^ (1/3 : ℝ)) := by
  let zeros := allCharacters rh grh
  let dirichlet := ofDirichletLFunction (rightOfHalf zeros) zeros
  let backend := BitTapeSharpBridgeVerified.backend BitTapeSharpVerified.privateScan
  let core := Probe.Cache.cachedBlock backend
  let main := Bundle.producer (Opening.Post.program (Probe.Rest.produce core)) Itinerary.block
  have paid : ∀ᶠ k : ℕ in atTop, BitTapeCacheVerified.Paid backend k := by
    filter_upwards [eventually_ge_atTop (15 : ℕ)] with k late
    obtain ⟨_, entry⟩ := Sharp.private_paid late
    obtain ⟨_, policy⟩ := Private.Capture.Slot.policy (P := Sharp.primes) late entry.1
    obtain ⟨_,_,_,spec⟩ := Private.Capture.Boot.complete rh dirichlet late entry policy
    exact BitTapeSharpBridgeVerified.credit late spec
  have funded : ∀ᶠ k : ℕ in atTop, Probe.Rest.Funded core rh dirichlet Itinerary.block k := by
    filter_upwards [paid, eventually_ge_atTop (15 : ℕ)] with k h late
    obtain ⟨a,s,gap,le,rate,capture⟩ := h
    obtain ⟨p,hp,c⟩ := Probe.Cache.capture backend rh dirichlet late le rate capture
    exact ⟨Order.Params.data,a,p,Itinerary.price,gap,le,hp,Itinerary.rate late,c,Itinerary.fields late⟩
  have carry : ∀ᶠ k : ℕ in atTop,
      Opening.Carry.Funded (Probe.Rest.produce core) rh dirichlet Itinerary.block k := by
    filter_upwards [funded, eventually_ge_atTop (15 : ℕ)] with k h late
    exact Probe.Rest.reduce core rh dirichlet Itinerary.block late h
  have budget : ∀ᶠ k : ℕ in atTop, Budget main k rh dirichlet := by
    filter_upwards [carry, eventually_ge_atTop (15 : ℕ)] with k h late
    obtain ⟨data,a,s,q,gap,le,h,g,u,v⟩ := h
    exact Bundle.budget late gap le (Opening.Post.rate late h) g
      (Opening.Carry.runs (Probe.Rest.produce core) rh dirichlet u) v
  have bound : ∀ᶠ k : ℕ in atTop, Bound (Mix.engine main Pre.block) k := by
    filter_upwards [budget, eventually_ge_atTop (15 : ℕ)] with k h late
    apply lower late rh dirichlet BitArithmeticVerifiedSources.region h _ (Mix.route main Pre.block k)
    filter_upwards [Pre.fits late rh dirichlet] with N fit
    exact fun _ _ => fit
  have h := growthFromWins (NativeLiteralPrimeTest.correct rh dirichlet) (wins bound.frequently)
  simpa only [Mix.once, Nat.cast_one, one_mul, main, core, backend,
    BitTapeSharpVerified.splitter, BitTapeCacheVerified.machine] using h

/-- For every positive slack, a single threshold works for all larger
inputs on the same machine. This also certifies the upper boundedness
needed to identify the real limsup with the usual asymptotic bound. -/
theorem eventualBound (rh : RiemannHypothesis) (grh : PrimitiveDirichletGRH)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      expectedTime N ≤ Real.exp (((64/9 : ℝ) ^ (1/3 : ℝ) + ε) * scale N) := by
  have growth := machineGrowth rh grh
  have bound := DFS.eventual growth.1 growth.2 (by positivity) 0 hε
  filter_upwards [bound, BitZDenominator.scale, eventually_gt_atTop (1 : ℕ)] with N h scale_eq hN
  rw [mean_eq rh grh hN, scale, Nat.cast_ofNat, ← scale_eq]
  exact h

/-- The manuscript also formulates the upper coefficient with only
composite inputs tending to infinity. -/
def compositeAtTop : Filter ℕ :=
  atTop ⊓ Filter.principal {N : ℕ | 1 < N ∧ ¬Nat.Prime N}

theorem compositeAtTop_neBot : compositeAtTop.NeBot := by
  rw [compositeAtTop, inf_principal_neBot_iff]
  intro s hs
  obtain ⟨a,ha⟩ := eventually_atTop.mp hs
  exact ⟨2 * (a+2), ha _ (by omega), by omega, Nat.not_prime_mul (by decide) (by omega)⟩

theorem compositeBound (rh : RiemannHypothesis) (grh : PrimitiveDirichletGRH) :
    limsup (fun N : ℕ => Real.log (max 1 (expectedTime N)) / scale N) compositeAtTop
      ≤ (64/9 : ℝ) ^ (1/3 : ℝ) := by
  let : compositeAtTop.NeBot := compositeAtTop_neBot
  let u := fun N : ℕ => Real.log (max 1 (expectedTime N)) / scale N
  let c := (64/9 : ℝ) ^ (1/3 : ℝ)
  have sub : compositeAtTop ≤ (atTop : Filter ℕ) := inf_le_left
  have pos : ∀ᶠ N : ℕ in atTop, 0 < scale N := by
    filter_upwards [BitZDenominator.scale, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0]
      with N h hp
    rw [scale, Nat.cast_ofNat, ← h]
    exact hp
  have lower : compositeAtTop.IsCoboundedUnder (· ≤ ·) u := by
    apply isCoboundedUnder_le_of_eventually_le compositeAtTop (x := (0 : ℝ))
    filter_upwards [pos.filter_mono sub] with N hN
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hN.le
  have upper : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) u := by
    refine ⟨c+1, ?_⟩
    change ∀ᶠ N : ℕ in atTop, u N ≤ c+1
    filter_upwards [pos, eventualBound rh grh 1 zero_lt_one, eventually_gt_atTop (1 : ℕ)] with N hN bound big
    have one := ((complete rh grh).2.2.2.1 N big).2.2.2.1
    have hlog := Real.log_le_log (zero_lt_one.trans_le one) bound
    rw [Real.log_exp] at hlog
    dsimp only [u]
    rw [max_eq_right one]
    exact (div_le_iff₀ hN).mpr hlog
  exact (limsup_le_limsup_of_le sub lower upper).trans (complete rh grh).2.2.2.2

end PaperTheorem

#print axioms PaperTheorem.allCharacters
#print axioms PaperTheorem.rightOfHalf
#print axioms PaperTheorem.dirichletAssumptions_iff
#print axioms PaperTheorem.complete
#print axioms PaperTheorem.eventualBound
#print axioms PaperTheorem.compositeBound
