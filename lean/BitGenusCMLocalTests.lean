module

public import BitGenusCMParameters

@[expose] public section

/-! The two tangent directions provide first-order parameters everywhere on the rational lifts. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


theorem local_step (T : N.Frame) (A : Ladder N) (x : Q L) (unit : A.P x ≠ 0)
    (h : L.Level O 32 F) (z : F x.val = 0) (t : Bool) :
    A.step t 32 (L.image O F) x ≠ 0 ↔ O.valuation (D 32 F (A.U t).v x.val) = 1 := by
  have hx : L.image O F x = 0 := by rw [image,z,red_zero]
  have two : (2 : κ O) ≠ 0 := by
    have e : red O 2 = 2 := by simpa using red_nat O 2
    rw [← e]
    exact red_ne T.two
  have a := (A.U t).bounded (by decide) h _ x.property
  rw [δ,z,mul_zero,sub_zero] at a
  rw [A.step_eq,(A.U t).apply (by decide) h]
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.ofNat_apply,hx,mul_zero,zero_mul,sub_zero,
    mul_ne_zero_iff]
  rw [and_iff_left unit,and_iff_right two]
  change red O (N.δ 32 F (A.U t).v x.val) ≠ 0 ↔ _
  rw [δ,z,mul_zero,sub_zero,ne_eq,red_eq_zero a,not_lt]
  exact ⟨le_antisymm a,fun e => e.ge⟩

theorem parameters (T : N.Frame) (x : Q L) : Nonempty (Patch N x) := by
  obtain ⟨u,v,i,j,hu,hv,ui,vi,uj,vj⟩ := T.axes
  obtain ⟨P,g,a⟩ := N.pair_at T.two T.good x.property
  let A : Ladder N := ⟨fun t => if t then ⟨T,v,hv⟩ else ⟨T,u,hu⟩,
    L.image O P,by exact ⟨by decide,P,g,rfl⟩⟩
  have unit : A.P x ≠ 0 := red_ne a
  obtain ⟨X,hX,zX,dX⟩ := local_test T x.property i
  obtain ⟨Y,hY,zY,dY⟩ := local_test T x.property j
  refine ⟨A,unit,L.image O X,L.image O Y,⟨by decide,_,hX,rfl⟩,⟨by decide,_,hY,rfl⟩,
    by rw [image,zX,red_zero],by rw [image,zY,red_zero],fun t => ?_,fun t => ?_⟩
  · rw [local_step T A x unit hX zX,dX]
    cases t <;> simp [A,ui,vi]
  · rw [local_step T A x unit hY zY,dY]
    cases t <;> simp [A,uj,vj]

theorem rank_horizontal {p : ℕ} [CharP (κ O) p] (T : N.Frame) {I : Type} [Fintype I]
    {H : I → Fn L O} (flat : ∀ i, N.Flat n (H i)) (li : LinearIndependent (κ O) H)
    (hn : Even n) (e : (n:κ O) = 0) [NeZero k] (ek : Even k) (uk : O.valuation k = 1)
    (big : n + 64*p ≤ k^2) :
    Fintype.card I * p^2 ≤ k^4 := by
  have em : Even (k^2) := by rw [sq]; exact ek.mul_right _
  have ed : Even (k^2 - n) := by
    obtain ⟨a,ha⟩ := em
    obtain ⟨b,hb⟩ := hn
    exact ⟨a-b,by omega⟩
  exact flat_bound T (fun x => Classical.choice (parameters T x)) flat li hn e ek uk ed
    (by omega : 64*p ≤ _) (by omega)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.rank_horizontal
