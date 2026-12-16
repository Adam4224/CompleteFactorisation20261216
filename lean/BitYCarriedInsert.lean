module

public import BitYCarriedEarly
public import BitYCarriedVolume
public import BitYPreAuto
public import BitYPreResidue

@[expose] public section

/-! The emitted insertion walks a prefix of the current table and
shares the unmodified suffix on a hit. -/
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

def push (x p e : T) := T.pair x (.pair p e)
def pp (f : PrimePower) := T.pair (num f.p) (.pair (num f.e) (.pair .nil .nil))
def pack : List PrimePower → T
  | [] => .nil
  | f::fs => .pair (pp f) (pack fs)
def vec : List ℕ → T
  | [] => .nil
  | q::qs => .pair (num q) (vec qs)

abbrev Power : Rel PrimePower := fun f =>
  more (RN f.p) (more (RN f.e) (more (BitXCode.Erased _ f.prime) (fun _ => True)))

theorem pack_ok (fs : List PrimePower) : RL Power fs (pack fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ⟨_,_,rfl,⟨rfl,rfl,rfl,trivial⟩,ih⟩

theorem vec_unique (r : RL RN xs t) : t=vec xs := by
  induction xs generalizing t with
  | nil => exact r
  | cons q xs ih =>
    obtain ⟨_,t,rfl,rfl,h⟩ := r
    rw [vec,ih h]

theorem previous (h : Call (delay BitYDelayed.tail x g η) .nil y i)
    {a ρ : T} {j : ℕ} (u : Within a ρ (delay BitYDelayed.tail x g η) j) :
    Within (.app (.lam (.app .arg (.literal .nil))) a) ρ y (j+i+6) :=
  (Within.app .lam u (h.run .arg .literal)).mono (by omega)

theorem enter (h : Call (delay BitYDelayed.tail x g (closure BitYDelayed.tail x ρ)) .nil y i)
    (u : Within a ρ x j) (v : Within b ρ g l) :
    Within (.app (.app (.lam (.lam (BitYDelayed.call BitYDelayed.tail))) a) b) ρ y (i+j+l+15) :=
  (Within.app (.app .lam u .lam) v (h.run (.app .lam Within.outer.left .lam) .literal)).mono (by omega)

theorem check {p q : ℕ} {d : Bool} (h : decide (q=p)=d)
    {a b ρ : T} {i j : ℕ} (x : Within a ρ (num q) i) (y : Within b ρ (num p) j) :
    Within (.app (.app YPrograms.code.instDecidableEqNat a) b) ρ (.bit d)
      (i+j+76*min q.size p.size+100) := by
  subst d
  exact eq_apply x y

noncomputable def addCode := YPrograms.code.KalaiCarriedFactors.addPrime
noncomputable def addStep := YPrograms.code.KalaiCarriedFactors.addPrime._f
noncomputable def addBody := addStep.right.right.right.right
noncomputable def addEnv (p : ℕ) (ρ : T) :=
  push .nil addStep.right.right (push (num p) addStep.right ρ)
noncomputable def addFn (p : ℕ) (ρ : T) := T.pair (.lam addBody) (addEnv p ρ)
def addCost (W n : ℕ) := n*(100*W+600)+250

theorem add_loop (ok : Fits W fs) (p : ℕ) (hp : p.Prime) (ρ η : T) :
    Call (delay BitYDelayed.tail (pack fs) (addFn p ρ) η) .nil
      (pack (addPrime p hp fs)) (addCost W fs.length) := by
  induction fs with
  | nil =>
    let e := push .nil addBody (push .nil (.lam addBody) (addEnv p ρ))
    have h := within_eval% addBody at e using []
    have t := head (BitYDelayCost.stop BitYDelayed.tail (addFn p ρ) η) (Call.body Within.lam) (Call.body h)
    rw [addPrime]
    exact t.mono (by unfold addCost; simp)
  | cons f fs ih =>
    let e := push (delay BitYDelayed.tail (pack fs) (addFn p ρ) η) addBody
      (push (pack (f::fs)) (.lam addBody) (addEnv p ρ))
    have a := ok.prime
    have b := ok.exp_size
    have one : Nat.size 1=1 := rfl
    rw [addPrime]
    by_cases same : f.p=p
    · rw [ite_eq_left same]
      have h := within_eval% addBody at e using [check (decide_eq_true same),add_apply]
      have t := head (BitYDelayCost.list (pp f) (pack fs) (addFn p ρ) η)
        (Call.body Within.lam) (Call.body h)
      exact t.mono (by unfold addCost; rw [List.length_cons,Nat.succ_mul fs.length,one]; omega)
    · rw [ite_eq_right same]
      have h := within_eval% addBody at e using [check (decide_eq_false same),previous (ih ok.tail)]
      have t := head (BitYDelayCost.list (pp f) (pack fs) (addFn p ρ) η)
        (Call.body Within.lam) (Call.body h)
      exact t.mono (by unfold addCost; rw [List.length_cons,Nat.succ_mul fs.length]; omega)

theorem insert (ok : Fits W fs) (p : ℕ) (hp : p.Prime)
    {a b c ρ : T} {i j k : ℕ} (u : Within a ρ (num p) i)
    (v : Within b ρ .nil j) (w : Within c ρ (pack fs) k) :
    Within (.app (.app (.app addCode a) b) c) ρ (pack (addPrime p hp fs))
      (i+j+k+addCost W W+50) := by
  let e := push (pack fs) addCode.right.right.right
    (push .nil addCode.right.right (push (num p) addCode.right ρ))
  have start : Within (.app (.app addStep (index 2)) (.literal .nil)) e (addFn p e) 12 :=
    Within.app (.app .lam (indexed 2 rfl) .lam) .literal .lam
  have h := enter (add_loop ok p hp e (closure BitYDelayed.tail (pack fs) e))
    (indexed 0 rfl) start
  have bound := Nat.mul_le_mul_right (100*W+600) ok.length
  exact (Within.app (.app (.app .lam u .lam) v .lam) w h).mono (by unfold addCost; omega)

end BitYCarried
#print axioms BitYCarried.insert
