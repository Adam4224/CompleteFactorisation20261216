module

public import EllipticGaussRepresentations
public import EllipticEpsteinLattice

@[expose] public section

/-! Astra 6.2. Common divisors of the coordinates partition the actual
representation counts, giving the square-factor contribution to the Epstein
series. -/

noncomputable section
namespace EllipticEpsteinGcd
open EllipticReducedKronecker EllipticGaussReduction EllipticGaussRepresentations
set_option maxHeartbeats 3500000

def All (q : Form) (n : ℤ) := {w : ℤ×ℤ // value q w.1 w.2=n}
def gcd {q : Form} {n : ℤ} (v : All q n) := Int.gcd v.1.1 v.1.2

def GcdLayer (q : Form) (n : ℤ) (d : ℕ) := {v : All q n // gcd v=d}

theorem homogeneous (q : Form) (d x y : ℤ) : value q (d*x) (d*y)=d^2*value q x y := by
  unfold value
  ring

theorem vectorNonzero {q : Form} {n : ℤ} (n0 : n≠0) (v : All q n) :
    v.1.1≠0 ∨ v.1.2≠0 := by
  by_contra! bad
  have h := v.2
  rw [bad.1,bad.2] at h
  exact n0 (by simpa [value] using h.symm)

theorem layerPos {q : Form} {n : ℤ} (n0 : n≠0) (v : All q n) : 0<gcd v := by
  have h := vectorNonzero n0 v
  unfold gcd
  by_contra! zero
  have d : Int.gcd v.1.1 v.1.2=0 := by omega
  exact h.elim (fun a=>a (Int.gcd_eq_zero_iff.mp d).1)
    (fun b=>b (Int.gcd_eq_zero_iff.mp d).2)

def normalized (d : ℕ) (z : ℤ×ℤ) : ℤ×ℤ :=
  (z.1/(d:ℤ),z.2/(d:ℤ))

theorem originalCoordinates {q : Form} {n : ℤ} {d : ℕ} (v : GcdLayer q n d) :
    (d:ℤ)*(normalized d v.1.1).1=v.1.1.1 ∧ (d:ℤ)*(normalized d v.1.1).2=v.1.1.2 := by
  have dx0 : ((gcd v.1:ℕ):ℤ)∣v.1.1.1 := Int.gcd_dvd_left v.1.1.1 v.1.1.2
  have dy0 : ((gcd v.1:ℕ):ℤ)∣v.1.1.2 := Int.gcd_dvd_right v.1.1.1 v.1.1.2
  have dx : ((d:ℕ):ℤ)∣v.1.1.1 := by rwa [v.2] at dx0
  have dy : ((d:ℕ):ℤ)∣v.1.1.2 := by rwa [v.2] at dy0
  exact ⟨by simpa only [normalized,mul_comm] using Int.ediv_mul_cancel dx,
    by simpa only [normalized,mul_comm] using Int.ediv_mul_cancel dy⟩

theorem normalizedValue {q : Form} {n : ℤ} {d : ℕ} (v : GcdLayer q n d) :
    n=(d:ℤ)^2*value q (normalized d v.1.1).1 (normalized d v.1.1).2 := by
  obtain ⟨x,y⟩ := originalCoordinates v
  rw [←homogeneous,x,y,v.1.2]

theorem squareDvd {q : Form} {n : ℤ} {d : ℕ} (v : GcdLayer q n d) :
    (d:ℤ)^2∣n := ⟨_,normalizedValue v⟩

theorem normalizedPrimitive {q : Form} {n : ℤ} {d : ℕ} (d0 : 0<d) (v : GcdLayer q n d) :
    Int.gcd (normalized d v.1.1).1 (normalized d v.1.1).2=1 := by
  obtain ⟨x,y⟩ := originalCoordinates v
  have e := v.2
  change Int.gcd v.1.1.1 v.1.1.2=d at e
  rw [←x,←y,Int.gcd_mul_left] at e
  change d*Int.gcd (normalized d v.1.1).1 (normalized d v.1.1).2=d at e
  have p : d*1=d*Int.gcd (normalized d v.1.1).1 (normalized d v.1.1).2 :=
    (mul_one d).trans e.symm
  exact (Nat.eq_of_mul_eq_mul_left d0 p).symm

def exactLayer {q : Form} {n : ℤ} {d : ℕ} (d0 : 0<d) (dv : (d:ℤ)^2∣n) :
    GcdLayer q n d ≃ Primitive q (n/(d:ℤ)^2) where
  toFun v := by
    refine ⟨normalized d v.1.1,normalizedPrimitive d0 v,?_⟩
    let z : ℤ × ℤ := normalized d v.1.1
    have e : n / (d:ℤ)^2 = ((d:ℤ)^2 * value q z.1 z.2) / (d:ℤ)^2 :=
      congrArg (fun x : ℤ => x / (d:ℤ)^2) (normalizedValue v)
    rw [Int.mul_ediv_cancel_left _ (by positivity : (d:ℤ)^2≠0)] at e
    exact e.symm
  invFun w := by
    refine ⟨⟨((d:ℤ)*w.1.1,(d:ℤ)*w.1.2),?_⟩,?_⟩
    · rw [homogeneous,w.2.2,mul_comm,Int.ediv_mul_cancel dv]
    · change Int.gcd ((d:ℤ)*w.1.1) ((d:ℤ)*w.1.2)=d
      rw [Int.gcd_mul_left,w.2.1,mul_one]
      rfl
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (originalCoordinates v).1 (originalCoordinates v).2
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext <;> apply Int.mul_ediv_cancel_left _ (by omega)

def SquareDivisors (n : ℤ) := {d : ℕ // 0<d ∧ (d:ℤ)^2∣n}

def splitExact {q : Form} {n : ℤ} (n0 : n≠0) :
    All q n ≃ Σ d : SquareDivisors n,Primitive q (n/(d.1:ℤ)^2) := by
  let toLayer (v : All q n) : GcdLayer q n (gcd v) := ⟨v,rfl⟩
  let A : All q n ≃ Σ d : SquareDivisors n,GcdLayer q n d.1 :=
    ⟨fun v=>⟨⟨gcd v,layerPos n0 v,squareDvd (toLayer v)⟩,toLayer v⟩,
      fun v=>v.2.1,
      fun _=>rfl,
      by
        rintro ⟨⟨d,d0,dv⟩,⟨v,h⟩⟩
        change gcd v=d at h
        subst d
        rfl⟩
  exact A.trans (Equiv.sigmaCongrRight (fun d=>exactLayer d.2.1 d.2.2))

end EllipticEpsteinGcd

#print axioms EllipticEpsteinGcd.exactLayer
#print axioms EllipticEpsteinGcd.splitExact
