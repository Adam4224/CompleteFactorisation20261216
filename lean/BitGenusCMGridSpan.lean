module

public import BitGenusCMGridPeriodic
public import BitGenusCMIntegralPowerSpan

@[expose] public section

/-! A uniform index for any full subgroup of the integral lattice. -/
noncomputable section
namespace BitGenusPeriodic
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPDeligneFrobenius
open BitGenusPowerIsometry BitGenusCM.Projective
open LPPInvertibleLattice LPPQuarticRealSubfield
open scoped nonZeroDivisors
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

variable {p : ℕ} {a b : ℤ} (I : Pairs p a b)
open LPPNativeDeligne BitGenusCM.CM LPPWeilBox
variable (R : Regular p a b)
include R

theorem uniform_index (S : AddSubgroup I.1.ideal) (h : ∀ x, ∃ n : ℕ, 0 < n ∧ n • x ∈ S) :
    ∃ m : ℕ, 0 < m ∧ ∀ x, m • x ∈ S := by
  let B := latticeBasis R I
  choose c pc hc using fun i => h (B i)
  let m := ∏ i, c i
  refine ⟨m,Finset.prod_pos (fun i _ => pc i),fun x => ?_⟩
  rw [← B.sum_repr x,Finset.smul_sum]
  apply S.sum_mem
  intro i _
  obtain ⟨d,e⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
  rw [smul_comm,show m = _ from e,mul_comm,mul_smul]
  exact S.zsmul_mem (S.nsmul_mem (hc i) d) _

theorem lattice_index (J : Pairs p a b) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : I.1.ideal, m • x.val ∈ J.1.ideal := by
  let S : AddSubgroup I.1.ideal :=
    (J.1.ideal.toAddSubgroup).comap (inclusionZ p a b I.1.ideal).toAddMonoidHom
  apply uniform_index I R S
  intro x
  obtain ⟨n,hn,h⟩ := ambient_torsion J R (residue J x.val)
  exact ⟨n,hn,(Submodule.Quotient.mk_eq_zero (J.1.ideal.restrictScalars ℤ)).mp h⟩

variable [Fact p.Prime] (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ,d^2 = deltaTwo p a b)
include ord reg

theorem orbit_index {n : ℕ} (hn : 0 < n) (S : AddSubgroup I.1.ideal)
    (start : latticeBasis R I 0 ∈ S)
    (stable : ∀ x ∈ S, (integral I ^ n) x ∈ S) :
    ∃ m : ℕ, 0 < m ∧ ∀ x, m • x ∈ S := by
  let i := inclusionZ p a b I.1.ideal
  let U := S.map i.toAddMonoidHom
  have ne : sat U ≠ ⊥ := by
    have h : (latticeBasis R I 0).val ∈ sat U :=
      ⟨1,by decide,by rw [one_smul];exact ⟨_,start,rfl⟩⟩
    intro e
    rw [e,Submodule.mem_bot] at h
    exact (latticeBasis R I).ne_zero 0 (Subtype.ext h)
  have full : sat U = ⊤ := by
    refine BitGenusThetaSmooth.simple R ord reg hn _ ne ?_
    rintro x ⟨m,hm,y,hy,e⟩
    change y.val = m • x at e
    refine ⟨m,hm,_,stable _ hy,?_⟩
    change ((integral I ^ n) y).val = _
    rw [integral,coe_pow,e,mul_smul_comm]
  apply uniform_index I R S
  intro x
  have h : x.val ∈ sat U := by rw [full]; trivial
  obtain ⟨m,hm,y,hy,e⟩ := h
  exact ⟨m,hm,(show y = m • x from Subtype.ext e) ▸ hy⟩
end BitGenusPeriodic
set_option linter.hashCommand false in
#print axioms BitGenusPeriodic.orbit_index
