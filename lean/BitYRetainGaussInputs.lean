module

public import BitYRetainGaussHNF
public import BitYBackendRate

@[expose] public section

/-! Instantiate both Hermite sweeps on the eight explicit generators.
The number of Bézout merges is fixed, so even an iterated polynomial
width bound has logarithmic rate zero. -/
namespace BitYRetainGauss
open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
variable {q : Form} {B : Basis} {m : ℤ}


open PrivateProductHNF PrivateIdealBasis
open ConcretePrivateMultiplier (index norm dot)
open KalaiClassLaw (Reduced)
variable {N : ℕ} {d : ℤ}



open BitYArithmetic (coeffLimit size_mul)
variable {W P D : ℕ} {u v : Zsqrtd d}

theorem Tiny.times (h : Tiny W u) (g : Tiny P v) (a : d.natAbs.size≤D) :
    Tiny (D+W+P+1) (u*v) := by
  have p := mul_limit h.1 g.1
  have q := mul_limit (mul_limit a h.2) g.2
  have r := mul_limit h.1 g.2
  have s := mul_limit h.2 g.1
  constructor
  · simp only [Zsqrtd.re_mul]
    exact plus_limit (p.trans (by omega)) q
  · simp only [Zsqrtd.im_mul]
    exact plus_limit (r.trans (by omega)) (s.trans (by omega))

theorem seed_bits (I : Reduced N) :
    ∀ z∈generators (KalaiClassLaw.disc N) I.a I.r, Tiny (N.size+3) z := by
  have b : I.a^2≤4*N := I.leading_square_bound
  have m : I.a ≤ 4*N := by nlinarith
  have p := (Nat.size_le_size m).trans (size_mul 4 N)
  rw [show Nat.size 4=3 from rfl] at p
  have l := I.lower
  have h := I.upper
  have r := Nat.size_le_size (show I.r.natAbs≤I.a by omega)
  intro z hz
  simp only [generators,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · simp [Tiny]
    omega
  · simp [Tiny,QuadraticIdeals.shift]
    omega

def genBits (N : ℕ) := 5*(N.size+3)+2
def vertBits (N : ℕ) := sweep (genBits N) 8
def horizBits (N : ℕ) := sweep (genBits N + vertBits N + 1) 8

theorem gen_bits (I T : Reduced N) (z : Zsqrtd (KalaiClassLaw.disc N)) (hz : z∈gen I T) :
    Tiny (genBits N) z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_products.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_products.mp hy
  have b : (KalaiClassLaw.disc N).natAbs.size ≤ N.size+3 := by
    have p := size_mul 3 N
    rw [show Nat.size 3=2 from rfl] at p
    rw [KalaiClassLaw.disc,Int.natAbs_neg,Int.natAbs_mul]
    change (3*N).size≤_
    omega
  exact ((seed_bits I x hx).times ((seed_bits T u hu).times (seed_bits T v hv) b) b).mono
    (by unfold genBits; omega)

theorem hnf_bits (I T : Reduced N) :
    Tiny (vertBits N) (vertical (gen I T)) ∧
    (∀ z∈gen I T, Tiny (genBits N+vertBits N+1) (subtract (vertical (gen I T)) z)) ∧
    Tiny (horizBits N) (horizontal (gen I T)) := by
  have h := hnf_sweep _ (gen_bits I T)
  have e : (gen I T).length=8 := rfl
  rw [e] at h
  exact h

open BitYBackend (Rate Cost)
variable {X : ℕ→Type} {m : Cost X}
theorem coeff_rate (h : Rate 0 m) : Rate 0 (fun N x => coeffLimit (m N x)) := by
  have c := Rate.c (X:=X) 1
  exact c.add (((h.add h).add c).left (h.add c))

theorem bez_rate (w : Rate 0 m) : Rate 0 (fun N x=>bezCost (m N x)) := by
  have c := Rate.c (X:=X)
  have l := coeff_rate w
  have t := ((w.left (((c 64).left l).add (c 60))).add ((c 30).left (w.add l))).add (c 96)
  have a := t.add ((c 136).left (l.add (w.add l)))
  have b := (c 3).left (w.left (((c 159).left w).add (c 192)))
  have g := (((w.add w).add (c 1)).left ((b.add ((c 2).left a)).add (c 500))).add (c 35)
  exact ((g.add ((c 30).left w)).add ((c 15).left l)).add (c 120)

theorem sweep_rate (h : Rate 0 m) (t : ℕ) : Rate 0 (fun N x => sweep (m N x) t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ((coeff_rate ih).add ih).add (Rate.c 1)

theorem hnf_rate (X : ℕ→Type) : Rate (X:=X) 0 (fun N _=>horizBits N) := by
  have h : Rate (X:=X) 0 (fun N _=>genBits N) :=
    ((Rate.c 5).left (Rate.bits.add (Rate.c 3))).add (Rate.c 2)
  exact sweep_rate ((h.add (sweep_rate h 8)).add (Rate.c 1)) 8

end BitYRetainGauss
#print axioms BitYRetainGauss.hnf_bits
#print axioms BitYRetainGauss.hnf_rate
