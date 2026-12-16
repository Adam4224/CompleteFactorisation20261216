module

public import BitYWindows

@[expose] public section

/-! Compute the running maximum of the public main tree.
Each pass reconstructs the current exponent by at most size(size N) steps. -/
namespace BitYSeed
open BitXCode BitYFeasible BitSeedSelection.IntegerSchedule
set_option maxHeartbeats 2700000

def edge (N z : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => mainStep N (edge N z i)

theorem edge_bound (N z i : ℕ) : edge N z i ≤ cap N z := by
  induction i with
  | zero => exact le_max_left _ _
  | succ i ih => exact closed _ _ _ ih

theorem append (N z i : ℕ) :
    mainTree N (i+1) z = max (mainTree N i z) (mainBox N (edge N z i)) := by
  have shift (z j : ℕ) : edge N z (j+1) = edge N (mainStep N z) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [edge,ih]; rfl
  induction i generalizing z with
  | zero => simp [mainTree,edge]
  | succ j ih =>
    rw [shift,mainTree,ih,← max_assoc]
    rfl

theorem tree_bound (N z i : ℕ) : mainTree N i z ≤ mainBox N (cap N z) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [append]
    refine max_le ih ?_
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have h := edge_bound N z i
    omega

variable {S : Type} {e : S → T} {w n d l : S → ℕ}

theorem ceiling (hn : Num e w n) (hd : Bounded e w d) :
    Bounded e w (fun s => cap (n s) (d s)) :=
  hd.max ((Bounded.const 10).mul ((baseCost hn).add (time hn)))

theorem edges (hn : Num e w n) (hd : Bounded e w d) (hl : Bounded e w l) :
    Bounded e w (fun s => edge (n s) (d s) (l s)) := by
  have m := (ceiling hn hd).small
  refine ⟨?_,m.mono (fun s => edge_bound _ _ _)⟩
  refine Num.recursion (x:=fun s => edge (n s) (d s)) hl.num hl.small m.bits
    (fun s i _ => Nat.size_le_size (edge_bound _ _ _)) hd.num ?_
  intro c _ curr
  let r := fun t : Index l => t.1
  exact step (hn.bind r c) ⟨curr,(m.pull r).mono (fun t => edge_bound _ _ _)⟩

theorem tree (hn : Num e w n) (hd : Bounded e w d) (hl : Bounded e w l) :
    Num e w (fun s => mainTree (n s) (l s) (d s)) := by
  have b := (box hn (ceiling hn hd)).width
  refine Num.recursion (x:=fun s i => mainTree (n s) i (d s)) hl.num hl.small b
    (fun s i _ => Nat.size_le_size (tree_bound _ _ _)) (.const 0) ?_
  intro c idx curr
  let r := fun t : Index l => t.1
  have src := hn.bind r c
  have ex := edges src ⟨hd.num.bind r c,hd.small.pull r⟩
    ⟨idx,(hl.small.pull r).mono (fun t => t.2.isLt.le)⟩
  exact (maximum curr (box src ex)).eq fun t => (append _ _ _).symm

theorem windows (hn : Num e w n) (j : Fin 5) :
    Num e w (fun s => mainWindow (n s) j) :=
  maximum (box hn (level hn (MainRoutedSchedule.route j)))
    (tree hn (level hn (MainRoutedSchedule.route j+1)) ⟨hn.size.size,hn.size.width⟩)

theorem width (hn : Num e w n) : Num e w (fun s => mainWidth (n s)) := by
  suffices ∀ F : Finset (Fin 5), Num e w (fun s => F.sup (mainWindow (n s))) from this _
  intro F
  induction F using Finset.induction_on with
  | empty => simpa using (Num.const (e:=e) (w:=w) 0)
  | @insert j F _ ih =>
    apply (maximum (windows hn j) ih).eq
    intro s
    rw [Finset.sup_insert]

open OneNorm.Auxiliary (degreeScale scale)
open AuxiliaryPrintedProfile (units delta Row)

theorem auxWidth (hn : Num e w n) : Num e w (fun s => auxiliaryWidth (n s)) := by
  have t : Bounded e w (fun s => auxiliaryPrintedTime (n s)) :=
    (Bounded.mk (degrees (.const degreeScale) (.const scale) hn)
      (degree_small hn _ _)).mul ⟨hn.size.size,hn.size.width⟩
  suffices ∀ L : List Row, Num e w (fun s => auxiliaryFrames (n s) L) from this _
  intro L
  induction L with
  | nil => exact .const 0
  | cons row _ ih =>
    have q : 0 ≤ units row.width := by unfold units; positivity
    have p : 0 ≤ delta := by unfold delta units; positivity
    exact maximum ((((Fraction.const _ q).mul (.nat t)).div _ p).ceil.power) ih

end BitYSeed

set_option linter.hashCommand false in
#print axioms BitYSeed.width
set_option linter.hashCommand false in
#print axioms BitYSeed.auxWidth
