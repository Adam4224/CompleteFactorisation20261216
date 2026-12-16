module

public import BitCMOrbit

@[expose] public section

/-! Transport any generic relation on the reduced abscissa to the four
complex arguments used in the specialization proof. -/
noncomputable section
namespace BitCMOrbit
open Filter BitGenusCM BitCMReduce BitCMGenericMaps
open scoped PeriodPair
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
variable {O : ValuationSubring ℂ} {a b s : ℂ} {a' b' r' : κ O}

def Rel (P Q : Polynomial O) (x y : ℂ) : Prop :=
  y * (Q.map O.subtype).eval x = (P.map O.subtype).eval x

def Sample (a b s : ℂ) (a' b' r' : κ O) (P Q : Polynomial O) : Prop :=
  ∀ R : κ O → ℂ → Prop, (∀ᶠ i in cofinite, ∀ x y, Red O x i → Rel P Q x y → R i y) →
    ∀ᶠ i in cofinite, ∃ x y z h : ℂ, Moves a b s x y z h ∧
      R i x ∧ R (D a' b' i) y ∧ R (T a' b' i) z ∧ R (J a' r' i) h

theorem sample (L : PeriodPair) {u w α : ℂ} (un : u ≠ 0)
    (hw : w ∉ L.lattice) (hy : ℘'[L] w = 0)
    (hαw : α*w ∉ L.lattice) (hαy : ℘'[L] (α*w) = 0)
    (ha : Red O (A L u) a') (hb : Red O (B L u) b') (hr : Red O (X L u w) r')
    (rs : 3*r'^2+a' ≠ 0) (two : (2:κ O) ≠ 0) (three : (3:κ O) ≠ 0)
    (safe : ∀ᶠ x in cofinite, ∀ z : ℂ, ℘[L] z = x → α*z ∉ L.lattice)
    {P Q : Polynomial O} (eq : ∀ z : ℂ, z ∉ L.lattice → α*z ∉ L.lattice →
      Rel P Q (X L u z) (X L u (α*z))) :
    Sample (A L u) (B L u) (X L u (α*w)) a' b' r' P Q := by
  intro R gen
  have four : (4:κ O) ≠ 0 := by rw [show (4:κ O) = 2*2 by ring];exact mul_ne_zero two two
  have clear : ∀ᶠ i in cofinite, ∀ z, Red O (X L u z) i → α*z ∉ L.lattice := by
    have td : Tendsto (fun x : ℂ => x / u) cofinite cofinite :=
      Function.Injective.tendsto_cofinite (fun _ _ h => (div_left_inj₀ un).mp h)
    let S := {x | ¬∀ z : ℂ, ℘[L] z = x/u → α*z ∉ L.lattice}
    have sf : S.Finite := td.eventually safe
    filter_upwards [BitCMReduce.avoid sf O] with i hi
    intro z hz h
    exact hi _ hz (fun e => e z (by rw [X,mul_div_cancel_left₀ _ un]) h)
  have good : ∀ᶠ i in cofinite, ∀ z, z ∉ L.lattice → Red O (X L u z) i →
      α*z ∉ L.lattice ∧ R i (X L u (α*z)) := by
    filter_upwards [clear,gen] with i h g
    intro z hz hx
    exact ⟨h z hx,g _ _ hx (eq z hz (h z hx))⟩
  obtain ⟨d,e,f⟩ := generic a' b' two three
  have j : Tendsto (J a' r') cofinite cofinite := shift r' (3*r'^2+a') rs
  filter_upwards [d,good,e.eventually good,f.eventually good,j.eventually good,
    eventually_cofinite_ne (0:κ O),eventually_cofinite_ne r'] with i di g g₂ g₃ gh nz ne
  obtain ⟨x,rx⟩ := Red.lift i
  obtain ⟨z,_,ez⟩ := BitCMSmooth.onto L (x/u)
  have hx : Red O (X L u z) i := by rw [X,ez,mul_div_cancel₀ _ un];exact rx
  obtain ⟨hz,hh,ht,hs,dz,tz,jz⟩ := source L un hw hy ha hb hr hx four nz ne di.1 di.2
  obtain ⟨b₁,r₁⟩ := g z hz hx
  obtain ⟨b₂,r₂⟩ := g₂ (2*z) hh dz
  obtain ⟨b₃,r₃⟩ := g₃ (3*z) ht tz
  obtain ⟨b₄,r₄⟩ := gh (z+w) hs jz
  rw [mul_left_comm α] at b₂ r₂ b₃ r₃
  rw [mul_add] at b₄ r₄
  exact ⟨_,_,_,_,moves L un hαw hαy b₁ b₂ b₃ b₄,r₁,r₂,r₃,r₄⟩
end BitCMOrbit
