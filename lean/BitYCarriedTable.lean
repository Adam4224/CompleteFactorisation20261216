module

public import BitYCarriedWidths
public import BitYCarriedModuli

@[expose] public section

/-! The coin numerator folds a dependent tuple of local root
tables. Inspect only each count, leaving every selector dormant. -/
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

open KalaiLocalRootCRT (Tables sizeProduct)
open KalaiLocalRootProgram (Code)
variable {D : ℤ}

abbrev RTable (D : ℤ) (n : ℕ) : Rel (Code D n) := fun obj =>
  more (RN obj.size) (more (Arrow (RF obj.size) (fun _=>RModularRoot D n) obj.pick)
    (more (BitXCode.Erased _ obj.exactPick) (fun _ => True)))
abbrev RT (D : ℤ) (fs : List PrimePower) := RTables D (RTable D) (moduli fs)
noncomputable def tableCode := YPrograms.code.KalaiLocalRootCRT.sizeProduct
noncomputable def tableStep := YPrograms.code.KalaiLocalRootCRT.sizeProduct._f
noncomputable def tableBody := tableStep.right.right.right.right
noncomputable def tableEnv (D : ℤ) (ρ : T) := push (integer D) tableStep.right ρ
noncomputable def tableFn (D : ℤ) (ρ : T) := T.pair tableStep.right.right (tableEnv D ρ)
def ReadEntry (g x y : T) (i : ℕ) :=
  ∃ a j k, Call g .nil a j ∧ Call a x y k ∧ j+k ≤ i

theorem table_previous (h : ReadEntry (delay BitYDelayed.tail x g η) t y i)
    {a b δ : T} {j k : ℕ} (u : Within a δ (delay BitYDelayed.tail x g η) j)
    (v : Within b δ t k) :
    Within (.app (.app (.lam (.app .arg (.literal .nil))) a) b) δ y (i+j+k+7) := by
  obtain ⟨_,_,_,p,q,h⟩ := h
  exact (q.run (previous p u) v).mono (by omega)

theorem takeSize (h : x.left = num n) {a δ : T} {j : ℕ} (u : Within a δ x j) :
    Within (.fst a) δ (num n) (j+1) := h ▸ u.fst

theorem table_loop (ok : Fits W fs) {cs : Tables D (moduli fs)}
    (rep : RT D fs cs x) (ρ η : T) :
    ReadEntry (delay BitYDelayed.tail (vec (moduli fs)) (tableFn D ρ) η) x
      (num (sizeProduct D (moduli fs) cs)) (fs.length*productFee W+200) := by
  induction fs generalizing x with
  | nil =>
    let e := push x tableBody (push .nil tableBody.lam
      (push .nil tableStep.right.right (tableEnv D ρ)))
    have w := within_eval% tableBody at e using []
    have t := head (BitYDelayCost.stop BitYDelayed.tail (tableFn D ρ) η)
      (Call.body Within.lam) (Call.body Within.lam)
    exact ⟨_,_,_,t,Call.body w,by simp⟩
  | cons f fs ih =>
    change Tables D (f.p^f.e::moduli fs) at cs
    change RP (RTable D (f.p^f.e)) (RT D fs) cs x at rep
    obtain ⟨s,t,rfl,hs,ht⟩ := rep
    let g := tableFn D ρ
    let e := push (.pair s t) tableBody
      (push (delay BitYDelayed.tail (vec (moduli fs)) g η) tableBody.lam
      (push (vec (moduli (f::fs))) tableStep.right.right (tableEnv D ρ)))
    have h := within_eval% tableBody at e using [BitYPre.mul_apply,takeSize (show s.left=num cs.1.size from hs.1),
      table_previous (ih ok.tail ht)]
    have r := head (BitYDelayCost.list (num (f.p^f.e)) (vec (moduli fs)) g η)
      (Call.body Within.lam) (Call.body Within.lam)
    have a : cs.1.size.size ≤ W := by
      rw [cs.1.size_eq_count]
      exact (Nat.size_le_size (root_count D (pow_pos f.prime.pos _))).trans ok.head
    have b := (Nat.size_le_size (table_bound fs cs.2)).trans ok.tail.width
    have m := Nat.mul_le_mul a (Nat.add_le_add_right (Nat.mul_le_mul_left 64 b) 60)
    exact ⟨_,_,_,r,Call.body h,by rw [List.length_cons,Nat.succ_mul fs.length]; unfold productFee at *; omega⟩

theorem table_run (ok : Fits W fs) {cs : Tables D (moduli fs)} (rep : RT D fs cs x)
    (u : Within a ρ (integer D) i) (v : Within b ρ (vec (moduli fs)) j)
    (w : Within c ρ x k) :
    Within (.app (.app (.app tableCode a) b) c) ρ (num (sizeProduct D (moduli fs) cs))
      (i+j+k+W*productFee W+260) := by
  let e := push x tableCode.right.right.right
    (push (vec (moduli fs)) tableCode.right.right (push (integer D) tableCode.right ρ))
  have step : Within (.app tableStep (index 2)) e (tableFn D e) 9 :=
    Within.app .lam (indexed 2 rfl) .lam
  obtain ⟨_,_,_,r,s,le⟩ := table_loop ok rep e (closure BitYDelayed.tail (vec (moduli fs)) e)
  have t := enter r (indexed 1 (x:=vec (moduli fs)) (ρ:=e) rfl) step
  have bound := Nat.mul_le_mul_right (productFee W) ok.length
  exact (Within.app (.app (.app .lam u .lam) v .lam) w (s.run t (indexed 0 rfl))).mono (by omega)

end BitYCarried
#print axioms BitYCarried.table_run
