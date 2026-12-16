module

public import BitTapeArenaMemory

@[expose] public section

namespace BitTape.Arena.Memory
set_option maxHeartbeats 3400000

theorem read (n u : ℕ) (s t : L) :
    Run false .read (bank (record n ++ s) [] (tally u) t)
      .rewind (bank (.last::s) [] (tally (n+u)) (tally n ++ t)) (n+1) := by
  induction n generalizing u t with
  | zero => rw [Nat.zero_add]; exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    have h : Run false .read (bank (record (n+1) ++ s) [] (tally u) t)
        .read (bank (record n ++ s) [] (tally (u+1)) (.mark::t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    rw [show n+1+u=n+(u+1) by omega,show tally (n+1)=tally n ++ [.mark] from List.replicate_succ',
      List.append_assoc,List.singleton_append]
    exact (h.trans (ih _ _)).mono (by omega)

theorem erase (n : ℕ) (s d t : L) :
    Run true .erase (bank (record n ++ s) [] d t)
      .write (bank (.last::s) [] d t) (n+1) := by
  induction n with
  | zero => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    have h : Run true .erase (bank (record (n+1) ++ s) [] d t)
        .erase (bank (record n ++ s) [] d t) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (h.trans ih).mono (by omega)

theorem write (n : ℕ) (s t : L) :
    Run true .write (bank s [] (tally n) t)
      .rewind (bank (tally n ++ s) [] [] t) (n+1) := by
  induction n generalizing s with
  | zero => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    have h : Run true .write (bank s [] (tally (n+1)) t)
        .write (bank (.mark::s) [] (tally n) t) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    rw [show tally (n+1)=tally n ++ [.mark] from List.replicate_succ',
      List.append_assoc,List.singleton_append]
    rw [←show tally (n+1)=tally n ++ [.mark] from List.replicate_succ']
    exact (h.trans (ih _)).mono (by omega)

theorem discard (n : ℕ) (x : L) :
    Run true .discard (setup x [] (tally n)) .done (setup x [] []) (n+1) := by
  induction n with
  | zero => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    have h : Run true .discard (setup x [] (tally (n+1)))
        .discard (setup x [] (tally n)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (h.trans ih).mono (by omega)

theorem read_run (xs : List ℕ) (n : ℕ) (s : L) :
    let x := serial xs ++ (record n ++ s)
    Run false .find (setup x (tally xs.length) []) .done (setup x [] (tally n))
      (2*x.length+4) := by
  intro x
  have h := seek false xs (record n ++ s) [] []
  rw [List.append_nil] at h
  have a := read n 0 s (serial xs).reverse
  have b := (h.trans a).trans (rewind _ _ _ _)
  simp only [List.reverse_append,List.reverse_reverse,List.length_append,
    List.length_reverse,length_tally,Nat.add_zero,List.append_assoc] at b
  have eq : (tally n).reverse=tally n := by simp [tally]
  rw [eq] at b
  change Run false .find (setup x (tally xs.length) []) .done
    (setup (serial xs ++ (record n ++ s)) [] (tally n)) _
  rw [show record n ++ s=tally n ++ .last::s by simp [record]]
  apply b.mono
  simp only [x,List.length_append,length_record]
  omega

theorem replace_run (xs : List ℕ) (n d : ℕ) (s : L) :
    let x := serial xs ++ (record n ++ s)
    Run true .find (setup x (tally xs.length) (tally d))
      .done (setup (serial xs ++ (record d ++ s)) [] []) (2*x.length+d+4) := by
  intro x
  have h := seek true xs (record n ++ s) (tally d) []
  rw [List.append_nil] at h
  have a := h.trans (erase n s _ _)
  have b := (a.trans (write d _ _)).trans (rewind _ _ _ _)
  rw [List.reverse_reverse,List.length_reverse] at b
  rw [show record d ++ s=tally d ++ .last::s by simp [record]]
  apply b.mono
  simp only [x,List.length_append,length_record]
  omega

end BitTape.Arena.Memory
#print axioms BitTape.Arena.Memory.read_run
#print axioms BitTape.Arena.Memory.replace_run
