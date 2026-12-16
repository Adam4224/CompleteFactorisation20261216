module

public import BitTapeDFSRule

@[expose] public section

namespace BitTape.DFS
open BitTape.Compact (bin bin_len)
open BitXHeap (Word encode)
set_option maxHeartbeats 1200000

theorem emit (s p r : L) (x : Word) :
    Run .emit (st s (bits x) [] [] p r []) .done
      (idle s p (.bit false::((bits (BitYBatch.tagged x)).reverse++r))) (2*x.length+1) := by
  induction x generalizing r with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b x ih =>
    have a : Run .emit (st s (bits (b::x)) [] [] p r [])
        (.digit b) (st s (bits x) [] [] p (.bit true::r) []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    have c : Run (.digit b) (st s (bits x) [] [] p (.bit true::r) [])
        .emit (st s (bits x) [] [] p (.bit b::.bit true::r) []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simp only [BitYBatch.tagged,bits,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    exact ((a.trans c).trans (ih (.bit b::.bit true::r))).mono (by omega)

theorem leaf (s p r : L) (n : ℕ) :
    (action .branch).Exec (call s p r n)
      (idle s p ((serial [n]).reverse++r)) (2*n.size+2) := by
  have a : Run .branch (call s p r n) .emit (call s p r n) 1 :=
    .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have c := emit s p r (encode n.size n)
  rw [BitXHeap.encode_length] at c
  simp only [serial,BitZOutput.write,BitZOutput.emit,List.append_nil,bits,List.map_append,
    List.map_cons,List.map_nil,List.reverse_append,List.reverse_singleton,List.cons_append,
    List.nil_append]
  exact act ((a.trans c).mono (by omega))

theorem wipe (s x a b p r : L) :
    Run .clear (st s x a b p r []) .right (st s [] a b (.last::p) r []) (x.length+1) := by
  induction x with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c x ih =>
    have h : Run .clear (st s (c::x) a b p r []) .clear (st s x a b p r []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    exact (h.trans ih).mono (by simp;omega)

theorem saveRight (s a b p r : L) :
    Run .right (st s [] a b p r []) .left (st s [] a [] (.last::(b.reverse++p)) r [])
      (b.length+1) := by
  induction b generalizing p with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c b ih =>
    have h : Run .right (st s [] a (c::b) p r []) .right (st s [] a b (c::p) r []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (c::p))).mono (by omega)

theorem saveLeft (s a p r : L) :
    Run .left (st s [] a [] p r []) .done (idle s (a.reverse++p) r) (a.length+1) := by
  induction a generalizing p with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c a ih =>
    have h : Run .left (st s [] (c::a) [] p r []) .left (st s [] a [] (c::p) r []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (c::p))).mono (by omega)

theorem split_exec (s p r : L) (n a b : ℕ) (ha : 1<a) :
    (action .branch).Exec (st s (bin n) (bin a) (bin b) p r [])
      (idle s (record a++(record b++p)) r) (n.size+a.size+b.size+4) := by
  have ne : (bin a).head?.isSome=true := by
    have g := Nat.lt_size.mpr (show 2^0≤a by omega)
    rw [←bin_len] at g
    cases h : bin a with
    | nil => rw [h,List.length_nil] at g; omega
    | cons => rfl
  have h : Run .branch (st s (bin n) (bin a) (bin b) p r [])
      .clear (st s (bin n) (bin a) (bin b) p r []) 1 := by
    apply Runs.one
    · simp only [rule,peek,st,setup,ne,ite_true]
    · intro j
      simp only [rule,peek,st,setup,ne,ite_true,Cmd.act,stay]
  have c := wipe s (bin n) (bin a) (bin b) p r
  have d := saveRight s (bin a) (bin b) (.last::p) r
  have e := saveLeft s (bin a) (.last::((bin b).reverse++(.last::p))) r
  rw [bin_len] at c d e
  simp only [record,List.append_assoc,List.singleton_append]
  exact act ((((h.trans c).trans d).trans e).mono (by omega))

end BitTape.DFS
#print axioms BitTape.DFS.leaf
#print axioms BitTape.DFS.split_exec
