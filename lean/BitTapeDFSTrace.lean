module

public import BitTapeDFSProgram

@[expose] public section

/-! A finite trace of the unfolded depth-first calls. Transition costs
are additive. No random requests are inserted between node traces. -/
namespace BitTape.DFS
open BitTape.Compact (bin)
open BitXHeap (Word)
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

def todo : Reply → List ℕ → List ℕ
  | none,ns => ns
  | some (a,b),ns => a::b::ns

def output (n : ℕ) : Reply → List ℕ
  | none => [n]
  | some _ => []

def pending : List ℕ → L
  | [] => []
  | n::ns => record n ++ pending ns

inductive Trace (B : Node) : List ℕ → List ℕ → Word → ℕ → Prop where
  | nil : Trace B [] [] [] 0
  | next {n o ns ps xs ys a b} (ok : Correct n o)
      (run : B.Exec (source n) (result n o) xs a)
      (tail : Trace B (todo o ns) ps ys b) :
      Trace B (n::ns) (output n o++ps) (xs++ys) (a+fee n+b)

variable {B : Node} {ns ps : List ℕ} {bs : Word} {k n : ℕ}

theorem Trace.correct (h : Trace B ns ps bs k) :
    ps.prod=ns.prod ∧ ∀ p∈ps,p.Prime := by
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | @next n o ns ps xs ys a b ok run tail ih =>
    rcases o with _|⟨u,v⟩
    · change n.Prime at ok
      simp only [todo] at ih
      exact ⟨by simp [output,ih.1],by simp [output,ok];exact ih.2⟩
    · obtain ⟨_,_,e⟩ := ok
      simp only [todo,List.prod_cons,←Nat.mul_assoc,e] at ih
      simpa only [output,List.nil_append,List.prod_cons] using ih

theorem serial_append (a b : List ℕ) :
    serial (a++b)=serial a++serial b := by
  simp only [serial,bits,BitZOutput.write_append,List.map_append]

theorem Trace.travel (h : Trace B ns ps bs k) (s r : L) :
    Travel B (idle s (pending ns) r) (idle s [] ((serial ps).reverse++r)) bs k := by
  induction h generalizing r with
  | nil => exact Draw.Runs.refl _ _
  | @next n o ns ps xs ys a b ok run tail ih =>
    rw [serial_append,List.reverse_append,List.append_assoc]
    rcases o with _|⟨u,v⟩
    · exact (one_leaf s (pending ns) r run).trans (ih _)
    · obtain ⟨g,f,e⟩ := ok
      exact (one_split s (pending ns) r run g f e).trans (ih r)

theorem Trace.exec (h : Trace B [n] ps bs k) :
    (program B).Exec (start n) (finish n (serial ps)) bs (k+overhead n (serial ps)) := by
  have a := h.travel (bin n) []
  rw [pending,pending,List.append_nil,List.append_nil] at a
  exact complete a

theorem Trace.paid (h : Trace B [n] ps bs k) :
    (program B).Paid (start n) (finish n (serial ps)) bs (2*(k+overhead n (serial ps))) :=
  h.exec.paid

theorem count_le {ps : List ℕ} (h : ∀p∈ps,p.Prime) : 2^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)).two_le (ih (fun q hq => h q (by simp [hq])))

def finalOverhead (n : ℕ) := 2*n.size+n.size*(2*n.size+1)+7

theorem Trace.output_le (h : Trace B [n] ps bs k) (hn : 1<n) :
    overhead n (serial ps) ≤ finalOverhead n := by
  obtain ⟨a,b⟩ := h.correct
  rw [List.prod_singleton] at a
  have cnt := (Nat.lt_size.mpr ((count_le b).trans a.le)).le
  have each : ∀p∈ps,p≤n := fun p hp => Nat.le_of_dvd (by omega) (a ▸ List.dvd_prod hp)
  have len := (BitZOutput.total_length ps n each).trans (Nat.mul_le_mul_right _ cnt)
  simp only [overhead,serial,bits,List.length_map,finalOverhead]
  omega

end BitTape.DFS
#print axioms BitTape.DFS.Trace.correct
#print axioms BitTape.DFS.Trace.paid
