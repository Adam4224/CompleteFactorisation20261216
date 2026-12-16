module

public import KalaiBinaryClassCursor
public import BitYArithmeticPow

@[expose] public section

/-! Bounds for every prime-power list accumulated by an actual
rectangle. The coefficient bound holds even before the cap test. -/
noncomputable section
namespace BitYCarried
open KalaiLocalRootCRT (PrimePower moduli modulus_positive carriedWeight)
open KalaiCarriedFactors (addPrime merge merged_product coefficientFactors coefficient_product)
open KalaiPhysicalFilter (modulus)
open KalaiPrimePowerRoots (weight)
open KalaiDyadicProposal (bandUpper)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {n m k q p W : ℕ} {xs d u v : List ℕ} {f : PrimePower} {fs : List PrimePower}

abbrev Valid (xs : List ℕ) := ∀ p∈xs, Nat.Prime p

theorem prime_prod (h : Valid xs) : 2^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h p List.mem_cons_self).two_le
      (ih (fun q a => h q (List.mem_cons_of_mem p a)))

theorem prime_size (h : Valid xs) (b : xs.prod.size ≤ W) : xs.length ≤ W := by
  have t := (prime_prod h).trans_lt (Nat.size_le.mp b)
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp t).le

structure Fits (W : ℕ) (fs : List PrimePower) : Prop where
  positive : ∀ f∈fs,0<f.e
  width : (modulus (moduli fs)).size ≤ W

theorem Fits.head (h : Fits W (f::fs)) : (f.p^f.e).size ≤ W :=
  (Nat.size_le_size (Nat.le_mul_of_pos_right _ (modulus_positive fs))).trans h.width

theorem Fits.tail (h : Fits W (f::fs)) : Fits W fs :=
  ⟨fun g a=>h.positive g (List.mem_cons_of_mem f a),
   (Nat.size_le_size (Nat.le_mul_of_pos_left (modulus (moduli fs))
     (pow_pos f.prime.pos f.e))).trans h.width⟩

theorem Fits.large (h : Fits W fs) : 2^fs.length ≤ modulus (moduli fs) := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    rw [List.length_cons,pow_succ']
    have lower : 2 ≤ f.p^f.e := f.prime.two_le.trans
      (Nat.le_self_pow (Nat.ne_of_gt (h.positive f List.mem_cons_self)) f.p)
    exact Nat.mul_le_mul lower (ih h.tail)

theorem Fits.length (h : Fits W fs) : fs.length ≤ W :=
  ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (h.large.trans_lt (Nat.size_le.mp h.width))).le

theorem Fits.prime (h : Fits W (f::fs)) : f.p.size ≤ W :=
  (Nat.size_le_size (Nat.le_self_pow (Nat.ne_of_gt (h.positive f List.mem_cons_self)) f.p)).trans h.head

theorem Fits.exponent (h : Fits W (f::fs)) : f.e ≤ W :=
  ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left f.prime.two_le f.e).trans_lt (Nat.size_le.mp h.head))).le

theorem size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))

theorem Fits.exp_size (h : Fits W (f::fs)) : f.e.size ≤ W := (size_self _).trans h.exponent

theorem add_positive (p : ℕ) (hp : p.Prime) (fs : List PrimePower)
    (pos : ∀ f∈fs,0<f.e) : ∀ f∈addPrime p hp fs,0<f.e := by
  induction fs with
  | nil => simp [addPrime]
  | cons f fs ih =>
    by_cases e : f.p=p
    · rw [addPrime,if_pos e]
      intro g hg
      rcases List.mem_cons.mp hg with rfl|h
      · exact Nat.succ_pos _
      · exact pos g (List.mem_cons_of_mem _ h)
    · rw [addPrime,if_neg e]
      intro g hg
      rcases List.mem_cons.mp hg with rfl|h
      · exact pos _ List.mem_cons_self
      · exact ih (fun g h=>pos g (List.mem_cons_of_mem _ h)) g h

theorem merged (h : Valid xs) (b : xs.prod.size ≤ W) : Fits W (merge xs h) := by
  refine ⟨?_,by rw [merged_product]; exact b⟩
  clear b
  induction xs with
  | nil => simp [merge]
  | cons p xs ih =>
    rw [merge]
    exact add_positive _ _ _ (ih _)

theorem raw_size (h : Valid xs) (b : xs.prod.size ≤ W) {p : ℕ} (hp : p∈xs) : p.size ≤ W := by
  have pos : 0<xs.prod := (pow_pos (by decide : 0<2) _).trans_le (prime_prod h)
  exact (Nat.size_le_size (Nat.le_of_dvd pos (List.dvd_prod hp))).trans b

theorem rectangle {i j K : ℕ} (legal : 2*i+j≤K)
    (hd : d.prod ≤ bandUpper i) (hu : u.prod ≤ bandUpper j) (hv : v.prod ≤ 2^(K-2*i-j)) :
    (d ++ d ++ u ++ v).prod.size ≤ K+4 := by
  have a : d.prod ≤ 2^(i+1) := hd.trans (Nat.sub_le _ _)
  have b : u.prod ≤ 2^(j+1) := hu.trans (Nat.sub_le _ _)
  apply Nat.size_le.mpr
  rw [List.prod_append,List.prod_append,List.prod_append]
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a a) b) hv)
  rw [←pow_add,←pow_add,←pow_add]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)

theorem combined (hd : Valid d) (hu : Valid u) (hv : Valid v) : Valid (d++d++u++v) := by
  intro p h
  simp only [List.mem_append] at h
  rcases h with ((a|a)|b)|c
  · exact hd p a
  · exact hd p a
  · exact hu p b
  · exact hv p c

theorem fitted (hd : Valid d) (hu : Valid u) (hv : Valid v)
    (b : (d++d++u++v).prod.size ≤ W) :
    Fits W (coefficientFactors d u v hd hu hv) :=
  merged (combined hd hu hv) b

end BitYCarried
#print axioms BitYCarried.fitted
#print axioms BitYCarried.rectangle
