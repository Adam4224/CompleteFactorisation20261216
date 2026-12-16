module

public import BitTapeEllipticNode
public import BitYScreenShape
public import BitYPrivateGateRate
public import BitTapeScreenReportHeader

@[expose] public section

/-! Serialized widths of local report trees. Even a packed unary
power with exponent one is charged by the extraction receipt. -/
noncomputable section
namespace BitTape.ScreenReport

open BitXCode (T num smallTree)
open SmallPart (Tree extract Factors)
open BitYPrivate
open BitYScreen (Cheap cheap_merged)
open BitCantorPaidTreeBound (potential)
open TreeIO (width)
open FastEllipticMergedReport (positive)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {a y A : ℕ}

theorem tree_width (y : ℕ) (t : Tree a) (h : a≤A) :
    width (smallTree t) ≤ 64*(A.size+1)*nodes t + extractPrice y t := by
  have nums (p : ℕ) (hp : p≤A) : width (num p) ≤ 4*A.size+1 :=
    (Genus.width_num _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size hp)) _)
  have t0 : width (.tag 0)≤16 := by decide
  have t1 : width (.tag 1)≤16 := by decide
  have t2 : width (.tag 2)≤16 := by decide
  have t3 : width (.tag 3)≤16 := by decide
  induction t with
  | one => simp only [smallTree,nodes,TreeIO.nil_width,Nat.mul_one];omega
  | prime p hp | exhausted p hp =>
    have := nums p h
    simp only [smallTree,nodes,TreeIO.pair_width,Nat.mul_one];omega
  | @split a b ga gb l r il ir =>
    have ha := (Nat.le_mul_of_pos_right a (show 0<b by omega)).trans h
    have hb := (Nat.le_mul_of_pos_left b (show 0<a by omega)).trans h
    have := nums a ha
    have := nums b hb
    have := il ha
    have := ir hb
    simp only [smallTree,nodes,TreeIO.pair_width,extractPrice]
    rw [Nat.mul_add (64*(A.size+1)),Nat.mul_add (64*(A.size+1)),Nat.mul_one]
    omega
  | @power a t k ih =>
    have ha : a ≤ A := (Nat.le_self_pow (by omega : k+1≠0) a).trans h
    have := Genus.width_num k
    have := nums a ha
    have := ih ha
    simp only [smallTree,nodes,TreeIO.pair_width,extractPrice]
    rw [Nat.mul_add (64*(A.size+1)),Nat.mul_one]
    omega

def shape (t : Tree a) : Prop := Cheap t ∧ nodes t≤3*a.size+potential a+2
def volume (a : ℕ) := 3*a.size+potential a+2
def reads (a : ℕ) := volume a*extractUnit a.size
def treeRoom (a : ℕ) := 64*(a.size+1)*volume a + reads a

theorem reached {t : Tree a} (h : ReachedTree t) : shape t :=
  ⟨fun ha => extract_price_le h ha,(reached_nodes h).trans (by omega)⟩

theorem price_extract {t : Tree a} (h : shape t) (y : ℕ) :
    extractPrice y t ≤ reads a :=
  (h.1 (y:=y) le_rfl).trans (Nat.mul_le_mul_right _ h.2)

theorem width_reached {t : Tree a} (h : shape t) : width (smallTree t) ≤ treeRoom a :=
  (tree_width 0 t le_rfl).trans (Nat.add_le_add (Nat.mul_le_mul_left _ h.2) (price_extract h 0))

theorem width_child {t : Tree a} (h : ReachedTree t) (ha : a≤A) :
    width (smallTree t) ≤ treeRoom A := by
  have n : nodes t≤volume A := (reached_nodes h).trans ((potential_mono ha).trans (by unfold volume;omega))
  exact (tree_width 0 t ha).trans (Nat.add_le_add (Nat.mul_le_mul_left _ n)
    ((extract_price_le h (Nat.size_le_size ha)).trans (Nat.mul_le_mul_right _ n)))

def factorRoom (y a : ℕ) := (4*y.size+4*a.size+4)*a.size+1

theorem width_factors {l : Factors} (ok : SmallPart.verified y l) (h : ∀ p ∈ l,p.2.size≤a.size) :
    width (factorsTree l) ≤ (4*y.size+4*a.size+4)*l.length+1 := by
  induction l with
  | nil => simp [factorsTree]
  | cons p l ih =>
    have hy := Nat.size_le_size (ok p (List.mem_cons_self ..)).2.1
    have := h p (List.mem_cons_self ..)
    have := Genus.width_num p.1
    have := Genus.width_num p.2
    have := ih (fun q e => ok q (List.mem_cons_of_mem _ e)) (fun q e => h q (List.mem_cons_of_mem _ e))
    simp only [factorsTree,factorTree,TreeIO.pair_width,List.length_cons,Nat.mul_succ]
    omega

theorem factor_bound (y : ℕ) (t : Tree a) :
    width (factorsTree (extract y t).1) ≤ factorRoom y a :=
  (width_factors (a:=a) (SmallPart.extractSound y t).1 (extract_size y t).2.2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (extract_size y t).1) _)

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.width_reached
