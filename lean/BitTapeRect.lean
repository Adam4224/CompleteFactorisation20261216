module

public import BitTapeRectTransfer
public import BitTapeCompile

@[expose] public section

/-! Rectangular binary multiplication on seven fixed tapes. The original
operands survive. Each pass rescans only the second operand and the
same-width accumulator. -/
namespace BitTape.Rect
open BitXHeap (value encode)

def price (a b : ℕ) := a*(2*b+3)+2*a+4*b+6

theorem price_le (a b : ℕ) : price a b ≤ 6*(a+1)*(b+1) := by
  unfold price
  ring_nf
  omega

def result (canonical : Bool) (x y : List Bool) : List Bool :=
  if canonical then trim (mulBits x y) else mulBits x y

private theorem loop_run (canonical : Bool) (x y u : List Bool) (l o : List Cell) (fit : u.length = y.length) :
    Runs (rule canonical) .loop (store (bits x) (bits y) l [] (bits u) [] o) .restoreLeft
      (store [] (bits y) ((bits x).reverse ++ l) [] [] [] ((bits (productFrom x y u)).reverse ++ o))
      (x.length*(2*y.length+3)+y.length+2) := by
  induction x generalizing u l o with
  | nil =>
    have start : Runs (rule canonical) .loop (store [] (bits y) l [] (bits u) [] o) .flush
        (store [] (bits y) l [] (bits u) [] o) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    have run := flush canonical [] (bits y) l (bits u) o
    simp only [bits_length,fit] at run
    simpa [bits,productFrom,Nat.add_left_comm 1] using start.trans run
  | cons b bs ih =>
    let s := sumBits b false u y
    have next := round canonical b bs y u l o fit
    have width : s.tail.length = y.length := by
      rw [List.length_tail,show s.length = u.length+1 from sum_length b false u y fit,fit]
      omega
    have rest := ih s.tail (.bit b :: l) (.bit (s.headD false) :: o) width
    have h := next.trans rest
    change Runs _ _ _ _
      (store [] (bits y) ((bits (b :: bs)).reverse ++ l) [] [] []
        ((bits (s.headD false :: productFrom bs y s.tail)).reverse ++ o)) _
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact h.mono (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)

theorem runs_exact (canonical : Bool) (x y : List Bool) :
    Runs (rule canonical) .seed (setup (bits x) (bits y) []) .done
      (setup (bits x) (bits y) (bits (result canonical x y))) (price x.length y.length) := by
  let p := mulBits x y
  have seed := seed_run canonical x y
  have run := loop_run canonical x y (List.replicate y.length false) [] [] (List.length_replicate ..)
  simp only [List.append_nil] at run
  have rewind := restore_left canonical [] (bits y) (bits x).reverse [] (bits p).reverse
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil,bits_length] at rewind
  have finish := emit canonical canonical (bits x) (bits y) [] p.reverse
  rw [show bits p.reverse = (bits p).reverse by simp [bits],List.length_reverse,mulBits_length] at finish
  have shape : (bits (if canonical then stripHigh p.reverse else p.reverse)).reverse ++ [] = bits (result canonical x y) := by
    cases canonical <;> simp [result,trim,bits,p]
  rw [shape] at finish
  exact (((seed.trans run).trans rewind).trans finish).mono (by unfold price; omega)

theorem runs (canonical : Bool) (x y : List Bool) :
    Runs (rule canonical) .seed (setup (bits x) (bits y) []) .done
      (setup (bits x) (bits y) (bits (result canonical x y))) (6*(x.length+1)*(y.length+1)) :=
  (runs_exact canonical x y).mono (price_le _ _)

theorem halts (canonical : Bool) (x y : List Bool) (p : ℕ) (stream : Stream) :
    (compile (rule canonical) .done).Halts stream (enter .seed (setup (bits x) (bits y) []) p)
      (enter .done (setup (bits x) (bits y) (bits (result canonical x y))) p)
      (2*price x.length y.length) :=
  (runs_exact canonical x y).halts (stopped canonical) p stream

def nat (n : ℕ) := bits (encode n.size n)

theorem runs_nat (a b : ℕ) :
    Runs (rule true) .seed (setup (nat a) (nat b) []) .done
      (setup (nat a) (nat b) (nat (a*b))) (price a.size b.size) := by
  have h := runs_exact true (encode a.size a) (encode b.size b)
  have shape : result true (encode a.size a) (encode b.size b) = encode (a*b).size (a*b) := by
    simp [result,trim_eq,mulBits_value,BitXHeap.value_encode (Nat.lt_size_self a),
      BitXHeap.value_encode (Nat.lt_size_self b)]
  rw [shape] at h
  simpa only [nat,BitXHeap.encode_length] using h

theorem halts_nat (a b p : ℕ) (stream : Stream) :
    (compile (rule true) .done).Halts stream (enter .seed (setup (nat a) (nat b) []) p)
      (enter .done (setup (nat a) (nat b) (nat (a*b))) p) (2*price a.size b.size) :=
  (runs_nat a b).halts (stopped true) p stream

end BitTape.Rect
#print axioms BitTape.Rect.halts_nat
#print axioms BitTape.Rect.price_le
