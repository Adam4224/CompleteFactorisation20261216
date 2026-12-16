module

public import BitYDelayed
public import BitYCost
public import BitYTrieScan

@[expose] public section

/-! Bounds on the emitted selectors and recursive table operations.
The size of the unrealized table does not occur in any bound. -/
namespace BitYDelayCost
open BitXCode BitYCost BitYDelayed
variable {next x step cap q t f y a b ρ e s : T} {i j k m n : ℕ}

def Prepare (next x step cap t : T) (n : ℕ) : Prop :=
  ∀ q, Within (prev next) (frame next x step cap q) t n

theorem stop (next step cap : T) : Prepare next .nil step cap .nil 6 :=
  fun _ => .no (Within.outer.left) .literal

theorem list (x xs step cap : T) :
    Prepare tail (.pair x xs) step cap (delay tail xs step cap) 16 :=
  fun _ => .yes Within.outer.left (.app Within.outer.right Within.outer.left.right .lam)

theorem number (n : ℕ) (step cap : T) :
    Prepare smaller (num (n+1)) step cap (delay smaller (num n) step cap)
      (15*(n+1).size+21) := by
  intro q
  have h : Within predBody
      (.pair (num (n+1)) (.pair predBody (frame smaller (num (n+1)) step cap q)))
      (num n) (15*(n+1).size+4) := BitYTrie.pred_counted _ (n+1)
  exact (Within.positive Within.outer.left (Nat.succ_pos n)
    (.app Within.outer.right (.app .lam Within.outer.left h) .lam)).mono (by omega)

theorem rest (prep : Prepare next x step cap t j) :
    Call (delay next x step cap) (.bit true) t (j+3) := by
  apply Call.body
  exact (Within.yes Within.arg (prep _)).mono (by omega)

theorem head (prep : Prepare next x step cap t j)
    (h : Call step x f i) (r : Call f t y k) :
    Call (delay next x step cap) .nil y (i+j+k+15) := by
  apply Call.body
  have reach : Within (index 2) (frame next x step cap .nil) step 6 :=
    exact_cost (BitYTrie.frame_counted 2 step rfl)
  exact (Within.no Within.arg (r.run (h.run reach Within.outer.left) (prep _))).mono (by omega)

def closure (next x ρ : T) : T :=
  .pair (call next) (.pair x (.pair (.lam (call next)) ρ))

theorem enter (arg : Within e ρ x m) (handler : Within s ρ step n)
    (prep : Prepare next x step (closure next x ρ) t j)
    (h : Call step x f i) (r : Call f t y k) :
    Within (.app (.app (.lam (.lam (call next))) e) s) ρ y (m+n+i+j+k+28) := by
  have body : Within (call next) (.pair step (closure next x ρ)) y (7+1+(i+j+k+15)+1) :=
    (head prep h r).run (.app .lam Within.outer.left .lam) .literal
  exact (Within.app (.app .lam arg .lam) handler body).mono (by omega)

theorem request (arg : Within e ρ (delay next x step cap) m)
    (prep : Prepare next x step cap t j)
    (h : Call step x f i) (r : Call f t y k) :
    Within (.app (.lam (.app .arg (.literal .nil))) e) ρ y (m+i+j+k+21) := by
  exact (Within.app .lam arg ((head prep h r).run .arg .literal)).mono (by omega)

theorem skip (arg : Within e ρ (delay next x step cap) m)
    (prep : Prepare next x step cap t j) :
    Within (.app (.lam (.app .arg (.literal (.bit true)))) e) ρ t (m+j+9) := by
  exact (Within.app .lam arg ((rest prep).run .arg .literal)).mono (by omega)

end BitYDelayCost

#print axioms BitYDelayCost.enter
#print axioms BitYDelayCost.request
#print axioms BitYDelayCost.number
