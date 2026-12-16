module

public import BitTapeFieldSearchExpand

@[expose] public section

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

open BitYSeed (body priced exp)
structure Test where
  k : ℕ
  x : Word
  mem : x ∈ candidates k

def state (d a : ℕ) := T.pair (num d) (num a)
def result (a : ℕ) := T.pair (num a) .nil
def data (t : Test) := state t.k (number t.x)
def response (t : Test) : T :=
  if check t.x t.k then .pair (result (number t.x)) (.bit false)
  else .pair (state t.k (number t.x+1)) (.bit true)

theorem step : Fast data Test.k response := by
  have h : Small Test.k Test.k := Small.scale
  have d : BitYSeed.Bounded data Test.k Test.k :=
    ⟨Num.of_small h (Fast.left (y:=fun t => num (number t.x)) Fast.input),h⟩
  have n : Num data Test.k (fun t => number t.x) :=
    ⟨(h.add (.const 1)).mono (fun t => (digits t.mem).1.le),
     Fast.right (x:=fun t => num t.k) Fast.input⟩
  have f : Fast data Test.k (fun t => tree pack t.x) := by
    apply BitYList.equal n.fast
    intro t
    rw [num,pack_eq,(digits t.mem).2]
  have v := expand (x:=Test.x) f ((h.add (.const 1)).mono
    (fun t => (BitYBinary.candidate t.mem).1.le))
  have test := v.check d (fun t => (BitYBinary.candidate t.mem).2)
  have next := (d.num.fast.pair (n.add (.const 1)).fast).pair (.const (.bit true))
  have done := (n.fast.pair (.const .nil)).pair (.const (.bit false))
  apply BitYList.equal (BitYBinary.zeroBranch test next done)
  intro t
  unfold response
  cases check t.x t.k <;> rfl

def code := T.pair (body step) .nil
def fee (d : ℕ) := (d+2)^exp step

theorem counted (t : Test) : Call code (data t) (response t) (fee t.k) :=
  ⟨body step,.nil,rfl,priced step t code⟩
end BitTape.FieldSearch
#print axioms BitTape.FieldSearch.counted
