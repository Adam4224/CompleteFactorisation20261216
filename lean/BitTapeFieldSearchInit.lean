module

public import BitTapeFieldSearchLoop
public import BitYSparseSeedRate
public import BitTapePairCost

@[expose] public section

/-! The only input for the field selection routine is the binary row
count. Compute the extension degree and initial monic counter locally. -/
noncomputable section
namespace BitTape.FieldSearch
open SparseBitPolynomial (Word)
open SparseBitSeed (lowWords lowWords_width lowWords_length candidates search check)
open SparseBitField (seedWord)
open SparseFieldSeedSearch (picked)
open BitTape.ScaleMath (bit)
open BitXHeap (encode value)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {d i n : ℕ}
open BitXCode (T num residue)
open BitYFeasible (Small Fast Num)
open BitYCost (Within Call)
open BitYBinary (Vec enc)
open BitYList (tree)

open SparseSolverField (width width_pos)
open BitXCursor.Heap (inputCode mountOps)
open BitYSeed (Bounded body priced exp)
open TreeIO (token)

theorem small : Small Nat.size width := by
  have dom : Small Nat.size Nat.size := Small.scale
  apply ((Small.const ((64:ℕ).size)).add (dom.add dom)).mono
  intro m
  have h : width m≤(64*m^2).size := Nat.clog_le_of_le_pow (Nat.lt_size_self _).le
  rw [pow_two] at h
  exact h.trans ((BitYArithmetic.size_mul _ _).trans (Nat.add_le_add_left (BitYArithmetic.size_mul _ _) _))

def first (m : ℕ) := state (width m) (2^width m)

theorem initial : Fast num Nat.size first := by
  have d : Bounded num Nat.size width := ⟨Num.of_small small BitYSparseSeed.widthFast,small⟩
  exact d.num.fast.pair d.power.fast

def emit := T.mk (.app (.literal (.pair TreeIO.write .nil))
  (.mk .arg (.literal .nil))) (.fst .arg)
def init := T.app (.lam emit) (.app (.lam (body initial)) (.fst .env))
def visits (m : ℕ) := (m.size+2)^exp initial+40*TreeIO.width (first m)+24

theorem build (m : ℕ) : Within init (inputCode m 0 [])
    (.pair (num (token (first m))) (num (width m))) (visits m) := by
  let e := inputCode m 0 []
  let s := TreeIO.frame emit (first m) e
  have raw : Within (.fst .env) e (num m) 2 := Within.env.left
  have t := Within.app Within.lam raw (priced initial m (.pair (body initial) e))
  have a : Within .arg s (first m) 2 := Within.arg
  have u := TreeIO.writes (first m) [] .nil
  rw [List.append_nil] at u
  have pair : Within (.mk .arg (.literal .nil)) s (.pair (first m) (.bits [])) 4 := Within.mk a Within.literal
  have r := Within.mk (Within.app Within.literal pair u) a.left
  rw [←TreeIO.number] at r
  exact (Within.app Within.lam t r).mono (by unfold visits;omega)

def price (m : ℕ) := Pair.cost m 0 (BitZGate.fuel init m 0 (visits m)) (token (first m)) (width m)

theorem price_small : Small Nat.size price := by
  have x : Small Nat.size Nat.size := Small.scale
  have v : Small Nat.size (fun m => TreeIO.width (first m)) :=
    ((Small.const 10).mul (small.add (.const 2))).mono
      (fun m => fits _ _ (by rw [Nat.size_pow];omega))
  have t : Small Nat.size (fun m => (token (first m)).size) := by simpa only [TreeIO.size] using v
  have c : Small Nat.size visits :=
    (((x.add (.const 2)).pow (exp initial)).add ((Small.const 40).mul v)).add (.const 24)
  have floor := (((((Small.const (mountOps init).length).add ((Small.const 9).mul x)).add
    (.const (11*(0:ℕ).size))).add (.const 15)).add (.const 12)).add (.const 8)
  have f := floor.add (((Small.const 93).mul c).add (.const 6))
  exact Pair.price_small (N:=id) (k:=fun _=>0) (a:=fun m => token (first m)) (b:=width) x (.const _) f t small.bits

end BitTape.FieldSearch
#print axioms BitTape.FieldSearch.build
#print axioms BitTape.FieldSearch.price_small
