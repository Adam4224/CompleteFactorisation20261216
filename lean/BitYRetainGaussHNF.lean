module

public import BitYRetainGaussXgcd
public import BitYRetainGaussBits

@[expose] public section

/-! An operand bound for the two Bézout reductions, including the first
column before its translation by the horizontal generator. -/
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



open BitYArithmetic (coeffLimit size_mul size_add)

def Tiny (W : ℕ) (z : Zsqrtd d) : Prop :=
  z.re.natAbs.size ≤ W ∧ z.im.natAbs.size ≤ W

variable {W P : ℕ} {u v : Zsqrtd d} {k : ℤ}

theorem Tiny.mono (h : Tiny W u) (b : W≤P) : Tiny P u :=
  ⟨h.1.trans b,h.2.trans b⟩

theorem mul_limit {x y : ℤ} (h : x.natAbs.size ≤ W) (g : y.natAbs.size ≤ P) :
    (x*y).natAbs.size ≤ W+P := by
  rw [Int.natAbs_mul]
  exact (size_mul _ _).trans (Nat.add_le_add h g)

theorem plus_limit {x y : ℤ} (h : x.natAbs.size ≤ W) (g : y.natAbs.size ≤ W) :
    (x+y).natAbs.size ≤ W+1 :=
  ((Nat.size_le_size (Int.natAbs_add_le x y)).trans (size_add _ _)).trans (by omega)

theorem minus_limit {x y : ℤ} (h : x.natAbs.size ≤ W) (g : y.natAbs.size ≤ W) :
    (x-y).natAbs.size ≤ W+1 :=
  ((Nat.size_le_size (Int.natAbs_sub_le x y)).trans (size_add _ _)).trans (by omega)

theorem Tiny.smul (h : Tiny W u) (g : k.natAbs.size≤P) : Tiny (P+W) (k • u) := by
  simpa [Tiny] using And.intro (mul_limit g h.1) (mul_limit g h.2)

theorem Tiny.plus (h : Tiny W u) (g : Tiny W v) : Tiny (W+1) (u+v) :=
  ⟨plus_limit h.1 g.1,plus_limit h.2 g.2⟩

theorem Tiny.minus (h : Tiny W u) (g : Tiny W v) : Tiny (W+1) (u-v) := by
  simpa [Tiny] using And.intro (minus_limit h.1 g.1) (minus_limit h.2 g.2)

theorem Tiny.shifted (h : Tiny W u) (g : Tiny P v) : Tiny (W+P+1) (subtract v u) := by
  have e := (Nat.size_le_size (Int.natAbs_ediv_le_natAbs u.im v.im)).trans h.2
  exact (h.mono (Nat.le_add_right _ _)).minus (g.smul e)

def sweep (W : ℕ) : ℕ → ℕ
  | 0 => W
  | n+1 => coeffLimit (sweep W n)+sweep W n+1

theorem sweep_le (W n : ℕ) : W≤sweep W n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [sweep]; omega

theorem swept (f : Zsqrtd d →ₗ[ℤ] ℤ)
    (small : ∀ {A : ℕ} {z : Zsqrtd d}, Tiny A z → (f z).natAbs.size≤A)
    (xs : List (Zsqrtd d)) (h : ∀ z∈xs, Tiny W z) :
    Tiny (sweep W xs.length) (gcdVector f xs) := by
  induction xs with
  | nil => simp [Tiny,gcdVector]
  | cons x xs ih =>
    have a := (h x (by simp)).mono (sweep_le W xs.length)
    have b := ih (fun z hz => h z (by simp [hz]))
    rw [List.length_cons,sweep,gcdVector]
    exact (a.smul (bezA_size (small a) (small b))).plus
      (b.smul (bezB_size (small a) (small b)))

theorem hnf_sweep (xs : List (Zsqrtd d)) (h : ∀ z∈xs, Tiny W z) :
    let V := sweep W xs.length
    Tiny V (vertical xs) ∧ (∀ z∈xs, Tiny (W+V+1) (subtract (vertical xs) z)) ∧
      Tiny (sweep (W+V+1) xs.length) (horizontal xs) := by
  intro V
  have g := swept imagCoord (fun t => t.2) xs h
  refine ⟨g,fun z hz => (h z hz).shifted g,?_⟩
  have u := swept (W:=W+V+1) realCoord (fun t => t.1) (xs.map (subtract (vertical xs))) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (h x hx).shifted g)
  rwa [List.length_map] at u

end BitYRetainGauss
#print axioms BitYRetainGauss.hnf_sweep
