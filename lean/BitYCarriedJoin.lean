module

public import BitYCarriedCrt
public import BitYCarriedModuli

@[expose] public section

/-! Actual cost of joining one tuple of local roots. The recursion redoes
the tail product, accounted for separately at every extension. -/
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
open BitYArithmetic (intMulCost intDivCost coeffLimit xgcdCost)
open BitYBird (int_size_mul int_size_add)
open KalaiRootCRT (ModularRoot)
open KalaiPhysicalFilter (joinLocal LocalRoots CoprimeChain joinAll)
variable {D : ℤ}


noncomputable def joinCode := YPrograms.code.KalaiPhysicalFilter.joinAll
noncomputable def joinStep := YPrograms.code.KalaiPhysicalFilter.joinAll._f
noncomputable def joinBody := joinStep.right.right.right.right.right
noncomputable def joinEnv (D : ℤ) (ρ : T) := push (integer D) joinStep.right ρ
noncomputable def joinFn (D : ℤ) (ρ : T) := T.pair joinStep.right.right (joinEnv D ρ)
def JoinRead (g x y : T) (i : ℕ) :=
  ∃ a b j k l, Call g .nil a j ∧ Call a .nil b k ∧ Call b x y l ∧ j+k+l ≤ i

theorem join_previous (h : JoinRead (delay BitYDelayed.tail x g η) t y i)
    {a b c δ : T} {j k l : ℕ} (u : Within a δ (delay BitYDelayed.tail x g η) j)
    (v : Within b δ .nil k) (w : Within c δ t l) :
    Within (.app (.app (.app (.lam (.app .arg (.literal .nil))) a) b) c) δ y (i+j+k+l+8) := by
  obtain ⟨_,_,_,_,_,p,q,r,h⟩ := h
  exact (r.run (q.run (previous p u) v) w).mono (by omega)

def joinFee (W : ℕ) := crtFee W + W*productFee W + 750

theorem join_loop (ok : Fits W fs) (cop : CoprimeChain (moduli fs))
    {rs : LocalRoots D (moduli fs)} (rep : RLocal D (moduli fs) rs x) (ρ η : T) :
    JoinRead (delay BitYDelayed.tail (vec (moduli fs)) (joinFn D ρ) η) x
      (residue (modulus (moduli fs)) (joinAll D (moduli fs) cop rs).val)
      (fs.length*joinFee W+W*productFee W+650) := by
  induction fs generalizing x with
  | nil =>
    let e := push x joinBody (push .nil joinBody.lam (push .nil joinBody.lam.lam
      (push .nil joinStep.right.right (joinEnv D ρ))))
    have w := within_eval% joinBody at e using []
    have t := head (BitYDelayCost.stop BitYDelayed.tail (joinFn D ρ) η)
      (Call.body Within.lam) (Call.body Within.lam)
    exact ⟨_,_,_,_,_,t,Call.body Within.lam,Call.body w,by simp⟩
  | cons f fs ih =>
    change LocalRoots D (f.p^f.e::moduli fs) at rs
    change RP (RModularRoot D (f.p^f.e)) (RLocal D (moduli fs)) rs x at rep
    obtain ⟨s,t,rfl,hs,ht⟩ := rep
    change s = residue (f.p^f.e) rs.1.val at hs
    subst s
    let g := joinFn D ρ
    let e := push (.pair (residue (f.p^f.e) rs.1.val) t) joinBody (push .nil joinBody.lam
      (push (delay BitYDelayed.tail (vec (moduli fs)) g η) joinBody.lam.lam
      (push (vec (moduli (f::fs))) joinStep.right.right (joinEnv D ρ))))
    have h := within_eval% joinBody at e using
      [local_run (x:=rs.1) (y:=joinAll D (moduli fs) cop.2 rs.2) cop.1
        (pow_pos f.prime.pos _) (modulus_positive fs) ok.head ok.tail.width,
       modulus_run ok.tail,join_previous (ih ok.tail cop.2 ht)]
    have r := head (BitYDelayCost.list (num (f.p^f.e)) (vec (moduli fs)) g η)
      (Call.body Within.lam) (Call.body Within.lam)
    exact ⟨_,_,_,_,_,r,Call.body Within.lam,Call.body h,by
      rw [List.length_cons,Nat.succ_mul fs.length]; unfold joinFee; omega⟩

theorem join_run (ok : Fits W fs) (cop : CoprimeChain (moduli fs))
    {rs : LocalRoots D (moduli fs)} (rep : RLocal D (moduli fs) rs x)
    (u : Within a ρ (integer D) i) (v : Within b ρ (vec (moduli fs)) j)
    (q : Within c ρ .nil k) (w : Within d' ρ x l) :
    Within (.app (.app (.app (.app joinCode a) b) c) d') ρ
      (residue (modulus (moduli fs)) (joinAll D (moduli fs) cop rs).val)
      (i+j+k+l+W*joinFee W+W*productFee W+730) := by
  let e := push x joinCode.right.right.right.right (push .nil joinCode.right.right.right
    (push (vec (moduli fs)) joinCode.right.right (push (integer D) joinCode.right ρ)))
  have step : Within (.app joinStep (index 3)) e (joinFn D e) 11 :=
    Within.app .lam (indexed 3 rfl) .lam
  obtain ⟨_,_,_,_,_,r,s,h,le⟩ := join_loop ok cop rep e (closure BitYDelayed.tail (vec (moduli fs)) e)
  have t := enter r (indexed 2 (x:=vec (moduli fs)) (ρ:=e) rfl) step
  have bound := Nat.mul_le_mul_right (joinFee W) ok.length
  exact (Within.app (.app (.app (.app .lam u .lam) v .lam) q .lam) w
    (h.run (s.run t .literal) (indexed 0 rfl))).mono (by omega)

end BitYCarried
#print axioms BitYCarried.join_run
