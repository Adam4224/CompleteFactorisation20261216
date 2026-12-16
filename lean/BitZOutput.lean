module

public import BitZGatePrice
public import BitZScheduler

@[expose] public section

/-! Each binary digit is preceded by a one. A zero in tag position
ends one prime. Output fragments are appended to a sequential port.
This also preserves the order of repeated prime leaves. -/
namespace BitZOutput
open BitXHeap
open BitYBatch (tagged)
open VerifiedFactorTree

def emit (p : ℕ) : Word := tagged (encode p.size p) ++ [false]

def write : List ℕ → Word
  | [] => []
  | p::ps => emit p ++ write ps

def parse (acc : Word) : Word → Option (List ℕ)
  | [] => if acc.isEmpty then some [] else none
  | [true] => none
  | false::bs => (parse [] bs).map (value acc.reverse :: ·)
  | true::b::bs => parse (b::acc) bs

def decode (w : Word) := parse [] w

theorem tagged_read (bs rest acc : Word) :
    parse acc (tagged bs ++ rest) = parse (bs.reverse ++ acc) rest := by
  induction bs generalizing acc with
  | nil => simp [tagged]
  | cons b bs ih => simp [tagged,parse,ih]

theorem read_write (ps : List ℕ) : decode (write ps) = some ps := by
  unfold decode
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [write,emit,List.append_assoc,tagged_read]
    simp only [List.append_nil,List.singleton_append,parse,List.reverse_reverse,
      value_encode (Nat.lt_size_self _),ih,Option.map_some]

theorem emit_length (p : ℕ) : (emit p).length = 2*p.size+1 := by simp [emit]

theorem write_append (xs ys : List ℕ) : write (xs++ys) = write xs ++ write ys := by
  induction xs <;> simp [write,List.append_assoc, *]

def output (t : Option Tree) := t.map (fun x => write x.primes)

def combine (a b : Option Word) := do return (← a) ++ (← b)

theorem combine_eq (a b : Option Tree) :
    combine (output a) (output b) =
    output (do return VerifiedFactorTree.Tree.node (← a) (← b)) := by
  cases a <;> cases b <;> simp [combine,output,VerifiedFactorTree.Tree.primes,write_append]

theorem total_length (ps : List ℕ) (N : ℕ) (le : ∀ p ∈ ps, p ≤ N) :
    (write ps).length ≤ ps.length * (2*N.size+1) := by
  induction ps with
  | nil => simp [write]
  | cons p ps ih =>
    have h := Nat.size_le_size (le p (by simp))
    have t := ih (fun q hq => le q (List.mem_cons_of_mem _ hq))
    rw [write,List.length_append,emit_length,List.length_cons,Nat.succ_mul ps.length]
    omega

end BitZOutput

set_option linter.hashCommand false in
#print axioms BitZOutput.read_write
