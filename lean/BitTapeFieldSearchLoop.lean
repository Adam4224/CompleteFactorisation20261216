module

public import BitTapeFieldSearchTest
public import Batteries.Tactic.OpenPrivate
public import BitTapeGenusWord
public import BitTapeSmallDivisorDecode
import all SparseBitSeed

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

open private search_mem from SparseBitSeed
open TreeIO (width)
def room (d : ℕ) := 30*(d+2)+fee d

theorem fits (d a : ℕ) (h : a.size ≤ d+2) :
    width (state d a)≤10*(d+2) := by
  rw [state,TreeIO.pair_width]
  have := Genus.width_num d
  have := Genus.width_num a
  have ds : d.size≤d := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

def RunsFrom (d i : ℕ) (l : List Word) : Prop :=
  ∀ j (h : j<l.length), l[j] ∈ candidates d ∧ number l[j]=i+j

theorem path {l : List Word} {x : Word} (fromSeq : RunsFrom d i l) (hit : search d l=some x) :
    TreeIO.Path code (room d) (state d i) (result (number x)) l.length := by
  induction l generalizing i with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨mem,num⟩ := fromSeq 0 (Nat.succ_pos _)
    change number y=i at num
    subst i
    change y ∈ candidates d at mem
    have s := counted ⟨d,y,mem⟩
    have sz := (digits mem).1
    have hs := fits d (number y) (by omega)
    simp only [response,data] at s
    rw [search] at hit
    split at hit
    next h =>
      rw [ite_eq_left h] at s
      injection hit with he
      subst x
      refine TreeIO.Path.last s ?_ (Nat.succ_pos _)
      unfold room result
      rw [TreeIO.pair_width,TreeIO.nil_width]
      have := Genus.width_num (number y)
      omega
    next h =>
      rw [ite_eq_right h] at s
      have tail : RunsFrom d (number y+1) l := by
        intro j hj
        obtain ⟨a,b⟩ := fromSeq (j+1) (Nat.succ_lt_succ hj)
        exact ⟨a,b.trans (by omega)⟩
      refine TreeIO.Path.next s ?_ (ih tail hit)
      have p : (number y+1).size≤d+2 := by
        apply Nat.size_le.mpr
        have r := Nat.lt_size_self (number y)
        rw [sz] at r
        rw [pow_succ]
        omega
      have := fits d (number y+1) p
      unfold room
      omega

def block := (TreeIO.loop code).seq SmallDivisor.decode
def cost (d : ℕ) := 2^d*TreeIO.fee code (room d)+1+1+(5*(d+1)+4)

theorem decode (x : Word) (m : x ∈ candidates d) :
    SmallDivisor.decode.Exec (TreeIO.state (result (number x)) false)
      (Pair.setup (FieldWord.literal x) [] [] []) (5*(d+1)+4) := by
  have r := SmallDivisor.Decoder.present (x.map bit)
  rw [List.length_map,(BitYBinary.candidate m).1] at r
  unfold result num
  rw [(digits m).2]
  exact (Sweep.identity Pair.Port).invoke SmallDivisor.Decoder.stopped r
    (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl) (by intro j h;cases h)

theorem exec (pos : 0<d) : block.Exec (TreeIO.state (state d (2^d)) true)
    (Pair.setup (FieldWord.literal (seedWord (picked d pos))) [] [] []) (cost d) := by
  have start : RunsFrom d (2^d) (candidates d) :=
    fun j h => ⟨List.getElem_mem h,ordered d j h⟩
  have ok := SparseBitSeed.exact_word d pos
  have a := TreeIO.pay (path start ok)
  rw [SparseBitSeed.candidate_length] at a
  exact a.seq (decode _ (search_mem _ _ ok))

end BitTape.FieldSearch
#print axioms BitTape.FieldSearch.exec
