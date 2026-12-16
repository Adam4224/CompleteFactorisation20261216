module

public import BitYCarriedMerge

@[expose] public section

/-! Price the emitted six-argument coefficient preparation. Its
factor list includes both copies of the d draw. -/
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
open BitXCode BitYCost
open BitXCode (index)
open BitYDelayed (delay)
open BitYDelayCost (head closure)
open BitYPre (indexed eq_apply add_apply mul_apply pow_apply)
variable {a b c d' x y z t g r u' e ρ η : T} {i j l : ℕ}

def append (a b : T) :=
  T.app (.app (.lam (.lam (.app (.lam listAppendBody) (.mk (.fst .outer) .arg)))) a) b

theorem append_body (xs ys : List ℕ) (ρ : T) :
    Within listAppendBody (push (.pair (vec xs) (vec ys)) listAppendBody ρ)
      (vec (xs++ys)) (30*xs.length+8) := by
  induction xs with
  | nil => exact (Within.no Within.arg.left Within.arg.right).mono (by simp)
  | cons x xs ih =>
    have h := Within.arg (x:=T.pair (vec (x::xs)) (vec ys)) (f:=.pair listAppendBody ρ)
    exact (h.left.yes (h.left.left.mk (Within.app .self
      (h.left.right.mk h.right) ih))).mono (by rw [List.length_cons]; omega)

theorem append_run {ys : List ℕ} (h : Within a ρ (vec xs) i) (k : Within b ρ (vec ys) j) :
    Within (append a b) ρ (vec (xs++ys)) (i+j+30*xs.length+30) :=
  (Within.app (.app .lam h .lam) k (.app .lam (Within.outer.left.mk Within.arg)
    (append_body xs ys _))).mono (by omega)

noncomputable def factorsCode := YPrograms.code.KalaiCarriedFactors.coefficientFactors
def factorsFee (W : ℕ) := mergeCost W W+100*W+300

theorem factors_run {a b c d' u' t ρ : T} {I J K L M P : ℕ}
    (hd : Valid d) (hu : Valid u) (hv : Valid v) (width : (d++d++u++v).prod.size ≤ W)
    (h0 : Within a ρ (vec d) I) (h1 : Within b ρ (vec u) J)
    (h2 : Within c ρ (vec v) K) (h3 : Within d' ρ .nil L)
    (h4 : Within u' ρ .nil M) (h5 : Within t ρ .nil P) :
    Within (.app (.app (.app (.app (.app (.app factorsCode a) b) c) d') u') t) ρ
      (pack (coefficientFactors d u v hd hu hv)) (I+J+K+L+M+P+factorsFee W) := by
  let e := push .nil ((T.right^[6]) factorsCode) (push .nil ((T.right^[5]) factorsCode)
    (push .nil ((T.right^[4]) factorsCode) (push (vec v) factorsCode.right.right.right
      (push (vec u) factorsCode.right.right (push (vec d) factorsCode.right ρ)))))
  have a := indexed 5 (x:=vec d) (ρ:=e) rfl
  have b := indexed 4 (x:=vec u) (ρ:=e) rfl
  have c := indexed 3 (x:=vec v) (ρ:=e) rfl
  have r := merged_run (combined hd hu hv) width
    (append_run (append_run (append_run a a) b) c) Within.literal
  have len := prime_size (combined hd hu hv) width
  simp only [List.length_append] at len
  exact (Within.app (.app (.app (.app (.app (.app .lam h0 .lam) h1 .lam) h2 .lam)
    h3 .lam) h4 .lam) h5 r).mono (by unfold factorsFee; simp only [List.length_append]; omega)

end BitYCarried
#print axioms BitYCarried.factors_run
