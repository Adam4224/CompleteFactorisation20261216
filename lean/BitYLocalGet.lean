module

public import BitYLocalOption

@[expose] public section

/-! Lookup and length on retained binary roots. A list has at
most four elements, so even linear access is constant here. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Two
open KalaiBinaryRoots (children roots mem_roots)
open BitYCarried (vec append_run previous binary_bound)
variable {xs : List ℕ} {r : ℕ}

theorem size_loop (xs : List ℕ) (ρ : T) (h : xs.length ≤ 4) :
    Within sizeOfListBody (push (vec xs) sizeOfListBody ρ) (num xs.length) (100*xs.length+15) := by
  induction xs with
  | nil => exact (Within.no Within.arg .literal).mono (by decide)
  | cons x xs ih =>
    rw [List.length_cons] at h ⊢
    have z := Within.arg (x:=T.pair (num x) (vec xs)) (f:=.pair sizeOfListBody ρ)
    have u := BitYPre.succ_apply (Within.app Within.self z.right (ih (by omega)))
    have := size_self xs.length
    exact (Within.yes z u).mono (by omega)

theorem length (h : xs.length ≤ 4) (v : Within x ρ (vec xs) i) :
    Within (sizeOfListBody.lam.app x) ρ (num xs.length) (i+500) :=
  (Within.app .lam v (size_loop xs ρ h)).mono (by omega)

theorem pred (v : Within x ρ (num n) i) :
    Within (predCode.app x) ρ (num (n-1)) (i+15*n.size+6) := by
  obtain ⟨_,l,h⟩ := v
  exact Within.mono (BitYArithmetic.pred_counted h) (by omega)

theorem get_loop (xs : List ℕ) (ρ : T) (h : xs.length ≤ 4) (i : Fin xs.length) :
    Within getListBody (push (.pair (vec xs) (num i.val)) getListBody ρ)
      (.pair (num (xs.get i)) .nil) (130*i.val+40) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    let z := fun n => Within.arg (x:=T.pair (T.pair (num x) (vec xs)) (num n))
      (f:=.pair getListBody ρ)
    cases i using Fin.cases with
    | zero =>
      have u := z 0
      exact (Within.yes u.left (Within.no u.right (Within.mk u.left.left .literal))).mono (by simp)
    | succ i =>
      have u := z (i.val+1)
      have j := pred u.right
      rw [Nat.add_sub_cancel] at j
      rw [List.length_cons] at h
      have q := Within.app Within.self (Within.mk u.left.right j) (ih (by omega) i)
      have := i.isLt
      have := size_self (i.val+1)
      exact (Within.yes u.left (Within.positive u.right (by omega) q)).mono (by
        rw [Fin.val_succ]; omega)

theorem get (h : xs.length ≤ 4) (n : Fin xs.length)
    (u : Within x ρ (vec xs) i) (v : Within y ρ (num n.val) j) :
    Within ((getListCall.fst.lam.lam.app x).app y) ρ (num (xs.get n)) (i+j+650) := by
  have t := n.isLt
  exact (Within.app (.app .lam u .lam) v (Within.left (Within.app .lam
    (Within.mk Within.outer.left Within.arg) (get_loop xs _ h n)))).mono (by omega)

end Two
end BitYLocal
#print axioms BitYLocal.Two.get
