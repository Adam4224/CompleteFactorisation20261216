module

public import SignedCellTransport
public import GaussianCellAssembly

@[expose] public section

/-! Astra 6.2. Signed two-point cancellation on the actual lattice
subset with the unnormalized physical Gaussian weight. -/
noncomputable section
namespace PhysicalSignedCell
open Finset SignedCellTransport GaussianCells GaussianMarginals
open scoped Classical BigOperators

variable {k : ℕ} (kp : 0<k) (x y : Window k) (ρ τ : ℝ)
def G (p : Fin k×(ℤ×ℤ)) := joint (x.axis p.1) (y.axis p.1) ρ τ p.2
def read (w : Window k) (t : Fin k) (i : ℤ) := (w.position t i).natAbs
def F (f g : ℕ→ℝ) (p : Fin k×(ℤ×ℤ)) := f (read x p.1 p.2.1)*g (read y p.1 p.2.2)

theorem observed (w : Window k) (j n : ℕ) (pn : n∈(w.side kp).points j) :
    read w (Window.tag kp j) (w.index (Window.tag kp j) n)=n := by
  have unit := congrArg Int.natAbs w.unit
  rw [Int.natAbs_mul] at unit
  have absOne : w.sign.natAbs=1 := Nat.eq_one_of_mul_eq_one_left unit
  rw [read,w.recovered kp _ _ pn,Int.natAbs_mul,absOne,one_mul,Int.natAbs_natCast]

theorem weights (z : Point) (mem : z∈Domain kp x y) :
    G x y ρ τ (place kp x y z)=GaussianCells.weight ρ τ ((x.side kp).coordinate z.2.1) ((y.side kp).coordinate z.2.2) := by
  obtain ⟨a,b⟩ := mem_product.mp (mem_sigma.mp mem).2
  change GaussianCells.weight ρ τ (coord (x.axis _) (x.index _ z.2.1)) (coord (y.axis _) (y.index _ z.2.2))=_
  dsimp only [place]
  rw [x.coordinates kp z.1 z.2.1 a,y.coordinates kp z.1 z.2.2 b]

theorem observations (f g : ℕ→ℝ) (z : Point) (mem : z∈Domain kp x y) :
    F x y f g (place kp x y z)=f z.2.1*g z.2.2 := by
  obtain ⟨a,b⟩ := mem_product.mp (mem_sigma.mp mem).2
  change f (read x _ (x.index _ z.2.1))*g (read y _ (y.index _ z.2.2))=_
  dsimp only [place]
  rw [observed kp x z.1 z.2.1 a,observed kp y z.1 z.2.2 b]

theorem localSum (f g : ℕ→ℝ) (E : ℝ) :
    let p := equalWeight _ (cellInhabited k kp (x.side kp) (y.side kp))
    let W := fun z : Point => GaussianCells.weight ρ τ ((x.side kp).coordinate z.2.1) ((y.side kp).coordinate z.2.2)
    |p.mean (fun z => W z*(f z.2.1*g z.2.2))/p.mean W|≤E →
    |∑p∈points kp x y,G x y ρ τ p*F x y f g p|≤E*∑p∈points kp x y,G x y ρ τ p := by
  intro p W h
  have bd := GaussianCellAssembly.localToSum _ (cellInhabited k kp (x.side kp) (y.side kp)) W (fun z => f z.2.1*g z.2.2)
    (fun _ _ => Real.exp_pos _) E h
  rw [points,sum_image (placeInjective kp x y),sum_image (placeInjective kp x y)]
  have w := sum_congr rfl (weights kp x y ρ τ)
  have both := sum_congr rfl (fun z (m : z∈Domain kp x y) => congrArg₂ (·*·) (weights kp x y ρ τ z m) (observations kp x y f g z m))
  rw [w,both];exact bd

theorem signed (a h K : ℕ) (Kp : 0<K) (dv : K∣k) (hk : h.Coprime K)
    (f g A B : ℕ→ℝ) (u v M N L₁ L₂ R δ x₀ y₀ : ℝ)
    (pr : |ρ|≤1) (tp : 0<τ) (t1 : τ≤1) (bx : |x₀|≤R) (by₀ : |y₀|≤R) (Lz : 0≤L₁) :
    let l := x.side kp
    let r := y.side kp
    let key := SignedPhases.key a h K
    let ε := 2*(Real.pi*(10*R*δ/τ^2))
    let V := 9*(Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(A t)^2)/K)*
       Real.sqrt ((∑t∈K.divisors,((K/t).totient:ℝ)*(B t)^2)/K)+u*N+M*v+u*v)
    ε<1 →
    (∀j∈range k,|PhasePooling.average (l.points j) f-A (key j)|≤u ∧ |A (key j)|≤M) →
    (∀j∈range k,|PhasePooling.average (r.points j) g-B (key j)|≤v ∧ |B (key j)|≤N) →
    (∀j∈range k,PhasePooling.average (l.points j) (fun n => |f n|)≤L₁) →
    (∀j∈range k,PhasePooling.average (r.points j) (fun n => |g n|)≤L₂) →
    (∀j∈range k,∀n∈l.points j,|l.coordinate n|≤R ∧ |l.coordinate n-x₀|≤δ) →
    (∀j∈range k,∀n∈r.points j,|r.coordinate n|≤R ∧ |r.coordinate n-y₀|≤δ) →
    |∑p∈points kp x y,G x y ρ τ p*F x y f g p|≤((V+ε*(L₁*L₂))/(1-ε))*∑p∈points kp x y,G x y ρ τ p := by
  intro l r key ε V tiny left right lm rm lc rc
  apply localSum
  exact signedGaussianCell a h K k Kp kp dv hk l r f g A B u v M N L₁ L₂ ρ τ R δ x₀ y₀ pr tp t1 bx by₀ Lz
    tiny left right lm rm lc rc

end PhysicalSignedCell
#print axioms PhysicalSignedCell.signed
