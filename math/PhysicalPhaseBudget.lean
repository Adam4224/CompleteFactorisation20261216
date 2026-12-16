module

public import PhysicalSignedPhase
public import PhysicalContentControls

@[expose] public section

/-! Astra 6.2. Signed and absolute residual estimates in an actual
arithmetic phase from the primitive zero hypothesis and its full-content bound. -/
noncomputable section
namespace PhysicalPhaseBudget
open Finset Real PhasePooling PhysicalSignedPhase PhysicalPhases ContentProjection
open scoped Classical BigOperators

theorem positive (S : Finset ℕ) (f : ℕ→ℝ) (fz : ∀n,0≤f n) : 0≤average S f :=
  div_nonneg (sum_nonneg (fun n _ => fz n)) (Nat.cast_nonneg _)

theorem mono (S : Finset ℕ) (f g : ℕ→ℝ) (le : ∀n,f n≤g n) : average S f≤average S g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun n _ => le n)) (Nat.cast_nonneg _)

theorem cap (S : Finset ℕ) (f : ℕ→ℝ) {a : ℝ} (az : 0≤a) (le : ∀n,f n≤a) : average S f≤a := by
  by_cases z : S.card=0
  · simp only [average,z,Nat.cast_zero,div_zero,az]
  · have p : 0<(S.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
    apply (div_le_iff₀ p).mpr
    exact (sum_le_sum (s:=S) (fun n _ => le n)).trans_eq (by simp [mul_comm])

def residual {y : ℕ} (o : Test y) (x len h z U : ℕ) (c : ℝ) (n : ℕ) :=
  o.read n-proxy o x len h z U c (n.gcd (DeterminantExceptions.modulus z h))

def price {y : ℕ} (o : Test y) (C M c ε : ℝ) (m x len : ℕ) :=
  (discrepancy o C m x len+2*M)/((len:ℝ)/m/2)+(2*ε/(1-ε))*(2*c)

theorem fromGRH (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧ ∀(y x len h k K b a z U ν : ℕ)
    (o : Test y) (M c τ L : ℝ),0≤M → 0≤c → 0<h*k → 2*(h*k)≤len → k=K*b → h.Coprime K →
    supportedOn b h → h.Coprime a → 0<τ → τ≤1/2 → τ*Real.log (2*(z:ℝ))≤L →
    let m := h*k
    let t := a.gcd K
    let P := ProgressionSieve.progression (x+1) len m a
    let f := residual o x len h z U c
    let A := mean (cell x len h) (fun n => n.gcd K) f t
    let ε := 2*(UniformPattern.error z ν m U len τ L+(m:ℝ)/len)
    let u := price o C M c ε m x len
    0≤ε → ε<1 → mean (cell x len h) (fun n => n.gcd K) o.read t≤M →
    |average P f-A|≤u ∧ |A|≤M+2*c ∧ average P (fun n => |f n|)≤M+6*c+u := by
  obtain ⟨C,cz,source⟩ := rawSigned grh
  refine ⟨C,cz,?_⟩
  intro y x len h k K b a z U ν o M c τ L Mz cz' mp wide factor hk sup unit tp ts sc m t P f A ε u ez small full
  let F := CellPeriods.fibre x len h K t
  let V (n : ℕ) := proxy o x len h z U c (n.gcd (DeterminantExceptions.modulus z h))
  have qz (n) : 0≤V n := proxyNonneg _ _ _ _ _ _ cz' _
  have q2 (n) : V n≤2*c := min_le_right _ _
  have Vle (S : Finset ℕ) : average S V≤2*c := cap S V (by linarith only [cz']) q2
  have fz (n) := (o.unit n).1
  have fF := positive F _ fz
  change average F o.read≤M at full
  have central : A=average F o.read-average F V := PhysicalPhases.averageSub F _ _
  have maxA : |A|≤M+2*c := by
    rw [central,abs_le];have lo := positive F V qz;have hi := Vle F;constructor <;> linarith only [full,fF,lo,hi,Mz,cz']
  have mass := source y x len h k K b a z U ν o c τ L cz' mp wide factor hk sup unit tp ts sc small
  change |average P f-A|≤(discrepancy o C m x len+2*|average F o.read|)/(P.card:ℝ)+(2*ε/(1-ε))*average F V at mass
  rw [abs_of_nonneg fF] at mass
  have pc := (SignedPhases.cardinality (x+1) len m a mp wide).1
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr (by omega)
  have lp := half_pos (div_pos lr (Nat.cast_pos.mpr mp))
  have scz : 0≤o.surcharge := by cases o <;> first | exact zero_le_one | exact zero_le_one.trans (le_max_left _ _)
  have dz : 0≤discrepancy o C m x len := by unfold discrepancy;positivity
  have head := div_le_div₀ (add_nonneg dz (mul_nonneg (by norm_num : (0:ℝ)≤2) Mz)) (add_le_add_right (mul_le_mul_of_nonneg_left full (by norm_num : (0:ℝ)≤2)) _) lp pc
  have theta : 0≤2*ε/(1-ε) := div_nonneg (mul_nonneg (by norm_num) ez) (sub_pos.mpr small).le
  have avg : |average P f-A|≤u := mass.trans (add_le_add head (mul_le_mul_of_nonneg_left (Vle F) theta))
  have sub : average P f=average P o.read-average P V := PhysicalPhases.averageSub P _ _
  have ab : average P (fun n => |f n|)≤average P o.read+average P V := by
    rw [show average P o.read+average P V=average P (fun n => o.read n+V n) by simp only [average,sum_add_distrib,add_div]]
    exact mono P _ _ (fun n => (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (fz n),abs_of_nonneg (qz n)]))
  exact ⟨avg,maxA,by linarith only [ab,sub,(abs_le.mp avg).2,(abs_le.mp maxA).2,Vle P]⟩

end PhysicalPhaseBudget
#print axioms PhysicalPhaseBudget.fromGRH
