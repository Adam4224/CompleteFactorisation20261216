module

public import IncomingBandLaw

@[expose] public section

/-! Astra 6.2. The root test, numerical child, incoming parent bands and own
count are all functions of one polynomial tape. The hypotheses below are
the individual arithmetic estimates at a child, before search. -/
noncomputable section
namespace JointDescent
open Finset FiniteExpectation OriginalFieldLaw DescendantRecurrence FieldIncidences CommonFieldStep IncomingBandLaw
open scoped BigOperators Classical
variable {E F J : Type*} [DecidableEq J]

def rootAt (M : Level E F J d) (q : ℕ) (z : Tape E ℕ) (w : F) := M.root q z.2 ⟨z.1,w⟩
def rootWeight (M : Level E F J d) (c : E→Law F) (q : ℕ) := density q (coeffAt c) (rootAt M q)
def rootLaw (M : Level E F J d) (c : E→Law F) (q : ℕ) (z : Tape E ℕ) :=
  conditioned (coeffAt c z) (rootAt M q z)
def bandAt (M : Level E F J d) (q : ℕ) (z : Tape E ℕ) (j : J) (w : F) :=
  M.test j q z.2 ⟨z.1,w⟩

structure PrimeEstimates (M : Level E F J d) (p : Law E) (c : E→Law F)
    (q : ℕ) (qp : 0<q) (K h η ν₀ V : ℝ) where
  exceptional : Tape E ℕ→Prop
  population : Tape E ℕ→ℝ
  reference : Tape E ℕ→J→ℝ
  nonneg : ∀z∈(residueEnv p q qp).support,0≤population z
  flat : ∀z∈(residueEnv p q qp).support,rootWeight M c q z≤h
  bandSum : ∀z∈(residueEnv p q qp).support,¬exceptional z → 0<rootWeight M c q z →
    ∑j∈M.bands, reference z j≤K/q
  mean : ∀z∈(residueEnv p q qp).support,¬exceptional z → 0<rootWeight M c q z → ∀j∈M.bands,
    (rootLaw M c q z).mean (bandAt M q z j)≤reference z j
  tail : ∀z∈(residueEnv p q qp).support,¬exceptional z → 0<rootWeight M c q z → ∀j∈M.bands,
    let P := rootLaw M c q z
    let X := bandAt M q z j
    P.prob (fun w => P.mean X/2 < |X w-P.mean X|)≤η
  square : ∀z∈(residueEnv p q qp).support,¬exceptional z → 0<rootWeight M c q z → ∀j∈M.bands,
    let P := rootLaw M c q z
    let X := bandAt M q z j
    P.mean (fun w => (X w/P.mean X)^2)≤2^2
  exceptionalMean : ∀z∈(residueEnv p q qp).support,exceptional z → 0<rootWeight M c q z →
    (rootLaw M c q z).mean (fun w => M.incoming q z.2 ⟨z.1,w⟩)≤(K/q)*population z
  rare : (residueEnv p q qp).prob exceptional≤ν₀
  energy : (residueEnv p q qp).mean (fun z => (population z)^2)≤V

def mass (M : Level E F J d) (p : Law E) (c : E→Law F) (Q : Finset ℕ)
    (B : ℕ→ℕ→Tape E F→Prop) :=
  ∑q∈Q,(1/(q:ℝ))*(∑s∈range q,(joint p c).prob (fun w => M.root q s w ∧ B q s w))
def activeBand (M : Level E F J d) (c : E→Law F) (O : J→ℕ→ℕ→Tape E F→Prop)
    (Q : Finset ℕ) (B : ℕ→ℕ→Tape E F→Prop) (j : J) (z : Tape E F) :=
  active (M.form z) (M.points j z.1) (M.parents j) Q M.y (fun l t => M.own c O j l t z)
    (fun q s => B q s z) (fun l t => M.μ c j l t z.1)
def ownBand (M : Level E F J d) (c : E→Law F) (O : J→ℕ→ℕ→Tape E F→Prop) (j : J) (z : Tape E F) :=
  CommonFieldStep.own (M.form z) (M.parents j) (fun l t => M.own c O j l t z)
def leakage (n : ℕ) (η ν₀ V : ℝ) := 2*Real.sqrt ((n:ℝ)*η)+Real.sqrt ν₀*Real.sqrt V

theorem debit (M : Level E F J d) (p : Law E) (c : E→Law F) (Q : Finset ℕ)
    (prime : ∀q∈Q,q.Prime) (B : ℕ→ℕ→Tape E F→Prop) (O : J→ℕ→ℕ→Tape E F→Prop)
    {K h c₀ η ν₀ V : ℝ} (kz : 0≤K) (hz : 0≤h) (pos : 0<c₀)
    (ref : ∀z∈(joint p c).support,∀j∈M.bands,∀l∈M.parents j,∀t∈range l,M.root l t z →
      ¬O j l t z → c₀*(M.T j*M.c j l/l)≤M.μ c j l t z.1)
    (est : ∀q, (hq : q∈Q) → PrimeEstimates M p c q (prime q hq).pos K h η ν₀ V) :
    (joint p c).mean (fun z => ∑j∈M.bands,activeBand M c O Q B j z)≤
    (joint p c).mean (fun z => ∑j∈M.bands,ownBand M c O j z)+
    (4/c₀)*((3*K/2)*mass M p c Q B+
      (h*K*leakage M.bands.card η ν₀ V)*(∑q∈Q,1/(q:ℝ))) := by
  apply integrate (joint p c) M.bands Q (activeBand M c O Q B) (ownBand M c O) M.root B M.test
    (show 0≤4/c₀ by positivity)
  · intro z hz' j hj
    exact M.perBand c j hj z Q prime B O pos (ref z hz' j hj)
  · intro q hq
    let a := est q hq
    have x := M.primeCharge p c q (prime q hq).pos (B q) a.exceptional a.population a.reference
      kz hz a.nonneg a.flat a.bandSum a.mean a.tail a.square a.exceptionalMean
    apply x.trans
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hz kz)
    apply add_le_add_right
    exact mul_le_mul (Real.sqrt_le_sqrt a.rare) (Real.sqrt_le_sqrt a.energy)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Reverse iteration in the real-valued probability measure of (3). -/
theorem iterate (E : ℕ→ℝ) (J : ℕ) {L ε : ℝ} (large : 1≤L) (ez : 0≤ε)
    (terminal : E J=0) (step : ∀i<J,E i≤L*(E (i+1)+ε)) :
    ∀i≤J,E i≤((J-i:ℕ):ℝ)*L^(J-i)*ε := by
  have lz : 0≤L := le_trans zero_le_one large
  have ind (n : ℕ) (hn : n≤J) : E (J-n)≤(n:ℝ)*L^n*ε := by
    induction n with
    | zero => simpa using terminal.le
    | succ n ih =>
      have h := ih (by omega)
      have a := step (J-(n+1)) (by omega)
      rw [show J-(n+1)+1=J-n by omega] at a
      apply a.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h ε) lz).trans ?_)
      have b : ε≤L^n*ε := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n) large) ez
      have t := mul_le_mul_of_nonneg_left b lz
      push_cast;rw [pow_succ]
      nlinarith only [t]
  intro i hi
  simpa only [Nat.sub_sub_self hi] using ind (J-i) (Nat.sub_le J i)

/-- Explicit log budget for the three errors after at most J amplifications. -/
theorem budget {D B c H T K : ℝ} {J : ℕ} (dp : 0<D) (jp : 0<J)
    (gauss : 3*B*Real.log D≤c*H) (arith : 3*B*Real.log D/2≤c*T)
    (growth : Real.log (3*(J:ℝ))+(J:ℝ)*K*Real.log D≤B*Real.log D/2) :
    (J:ℝ)*(D^K)^J*(D^(-(3*B/2))+Real.exp (-(c*H/2))+Real.exp (-(c*T)))≤D^(-B) := by
  have jpos : (0:ℝ)<J := Nat.cast_pos.mpr jp
  have h1 : Real.exp (-(c*H/2))≤D^(-(3*B/2)) := by
    rw [Real.rpow_def_of_pos dp,Real.exp_le_exp];linarith only [gauss]
  have h2 : Real.exp (-(c*T))≤D^(-(3*B/2)) := by
    rw [Real.rpow_def_of_pos dp,Real.exp_le_exp];linarith only [arith]
  have nonneg : 0≤(J:ℝ)*(D^K)^J := mul_nonneg jpos.le (pow_nonneg (Real.rpow_pos_of_pos dp K).le _)
  apply (mul_le_mul_of_nonneg_left (show D^(-(3*B/2))+Real.exp (-(c*H/2))+Real.exp (-(c*T))≤
      3*D^(-(3*B/2)) by linarith only [h1,h2]) nonneg).trans
  rw [show (J:ℝ)*(D^K)^J*(3*D^(-(3*B/2)))=(3*J)*(D^K)^J*D^(-(3*B/2)) by ring,
    ←Real.exp_log (show 0<3*(J:ℝ) by positivity),Real.rpow_def_of_pos dp,
    ←Real.exp_nat_mul,Real.rpow_def_of_pos dp,Real.rpow_def_of_pos dp,
    ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [growth]

end JointDescent
#print axioms JointDescent.debit
#print axioms JointDescent.iterate
#print axioms JointDescent.budget
