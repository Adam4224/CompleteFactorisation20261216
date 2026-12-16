module

public import PhysicalPhases
public import ArithmeticStripSource
public import DeterminantTransfer

@[expose] public section

/-! Astra 6.2. The signed arithmetic discrepancy in one actual phase,
for the ordinary or complete marked smoothness test with its clipped proxy.
The nonprincipal sums start from the primitive Dirichlet zero hypothesis. -/
noncomputable section
namespace PhysicalSignedPhase
open Finset ScalarPopulations PhasePooling ContentProjection PhysicalPhases
open scoped Classical BigOperators

inductive Test (y : ℕ)
  | ordinary
  | band (P : ℕ) (J : Finset ℕ) (w : ℕ→ℝ) (pp : 0<P) (subset : J⊆Ioc P (2*P))
      (parents : ∀p∈J,p.Prime ∧ y<p) (weights : ∀p∈J,0≤w p ∧ w p≤1)

def Test.read {y : ℕ} : Test y→ℕ→ℝ
  | .ordinary => ScalarPopulations.ordinary y
  | .band _ J w _ _ _ _ => marked y J w

def Test.surcharge {y : ℕ} : Test y→ℝ
  | .ordinary => 1
  | .band P _ _ _ _ _ _ => max 1 ((P:ℝ)^(1-(1/2+SmoothPrefixTransfer.loss)))

theorem Test.unit {y : ℕ} (o : Test y) (n : ℕ) : 0≤o.read n ∧ o.read n≤1 := by
  cases o with
  | ordinary => simp only [Test.read,ScalarPopulations.ordinary];split <;> norm_num
  | band P J w pp sub pr wt => exact markedUnit y J w n pr wt

def discrepancy {y : ℕ} (o : Test y) (C : ℝ) (m x len : ℕ) :=
  (2*(C*(m:ℝ)^SmoothPrefixTransfer.loss)*((x+len:ℕ):ℝ)^(1/2+SmoothPrefixTransfer.loss))*o.surcharge

theorem rawPhase (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(y x len m a : ℕ) (o : Test y),0<m →
    let P := ProgressionSieve.progression (x+1) len m a
    let S := pool (x+1) len m (a.gcd m)
    let φ : ℝ := (m/(a.gcd m)).totient
    |(∑n∈P,o.read n)-(∑n∈S,o.read n)/φ|≤discrepancy o C m x len := by
  obtain ⟨C,cz,pre⟩ := ArithmeticStripSource.sharp grh
  refine ⟨C,cz,?_⟩
  intro y x len m a o mp
  have ez : 0≤SmoothPrefixTransfer.loss := by norm_num [SmoothPrefixTransfer.loss]
  have az : 0≤1/2+SmoothPrefixTransfer.loss := by linarith only [ez]
  cases o with
  | ordinary =>
    simpa only [Test.read,Test.surcharge,discrepancy,mul_one] using SmoothPhaseBounds.ordinaryPhase x len m a y mp az ez cz (pre y)
  | band P J w pp sub pr wt =>
    exact SmoothPhaseBounds.weightedPhase x len m a y P mp pp J w sub pr wt az ez cz (pre y)

def proxy {y : ℕ} (o : Test y) (x len h z U : ℕ) (c : ℝ) (s : ℕ) :=
  min (if s≤U then ContentProjection.mean (cell x len h) (fun n => n.gcd (DeterminantExceptions.modulus z h)) o.read s else 0) (2*c)

theorem proxyNonneg {y : ℕ} (o : Test y) (x len h z U : ℕ) {c : ℝ} (cz : 0≤c) (s : ℕ) :
    0≤proxy o x len h z U c s := by
  apply le_min _ (mul_nonneg (by norm_num) cz)
  split
  · exact div_nonneg (sum_nonneg (fun n _ => (o.unit n).1)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem proxyOutside {y : ℕ} (o : Test y) (x len h z U : ℕ) {c : ℝ} (cz : 0≤c) (s : ℕ) (out : U<s) :
    proxy o x len h z U c s=0 := by simp [proxy,not_le.mpr out,mul_nonneg (by norm_num : (0:ℝ)≤2) cz]

theorem rawSigned (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(y x len h k K b a z U order : ℕ)
    (o : Test y) (c τ L : ℝ),0≤c → 0<h*k → 2*(h*k)≤len → k=K*b → h.Coprime K →
    supportedOn b h → h.Coprime a → 0<τ → τ≤1/2 → τ*Real.log (2*(z:ℝ))≤L →
    let m := h*k
    let t := a.gcd K
    let P := ProgressionSieve.progression (x+1) len m a
    let F := CellPeriods.fibre x len h K t
    let V := fun n : ℕ => proxy o x len h z U c (n.gcd (DeterminantExceptions.modulus z h))
    let A := ContentProjection.mean (cell x len h) (fun n => n.gcd K) (fun n => o.read n-V n) t
    let ε := 2*(UniformPattern.error z order m U len τ L+(m:ℝ)/len)
    ε<1 → |average P (fun n => o.read n-V n)-A|≤
      (discrepancy o C m x len+2*|average F o.read|)/(P.card:ℝ)+(2*ε/(1-ε))*average F V := by
  obtain ⟨C,cz,raw⟩ := rawPhase grh
  refine ⟨C,cz,?_⟩
  intro y x len h k K b a z U order o c τ L pos mp wide factor hk supp unit tp ts sc m t P F V A ε small
  have est := raw y x len m a o mp
  have eq : a.gcd m=t := content factor supp unit
  have feq : pool (x+1) len m (a.gcd m)=F := by rw [eq];exact poolIsFibre _ _ _ _ _ _ _ factor hk supp (Nat.gcd_dvd_right _ _)
  dsimp only at est
  rw [feq,eq] at est
  exact PhysicalPhases.signedPhase x len h k K b a z U order mp wide factor hk supp unit o.read
    (proxy o x len h z U c) (proxyNonneg _ _ _ _ _ _ pos) (proxyOutside _ _ _ _ _ _ pos) tp ts sc small est

end PhysicalSignedPhase
#print axioms PhysicalSignedPhase.rawSigned
