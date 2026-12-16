module

public import BitTapeRadixRule

@[expose] public section

/-! One record crosses the delimiter at one selected bucket. Copying
consumes the record on the source and accumulates a reversed record. -/
namespace BitTape.StableRadix

private theorem todo_run (b : Bool) (todo : List Bool) (tail dst spare : List Cell) :
    Runs rule (.todo b) (orient b (bits todo ++ tail) dst spare)
      (.todo b) (orient b tail ((bits todo).reverse ++ dst) spare) todo.length := by
  induction todo generalizing dst with
  | nil => exact .refl _ _
  | cons bit bs ih =>
    have h := (Control.copy_todo (b:=b) (a:=bit) (src:=bits bs ++ tail)
      (dst:=dst) (spare:=spare)).trans (ih (.bit bit :: dst))
    simpa only [bits, List.map_cons, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.nil_append, List.length_cons, Nat.add_comm 1] using h

private theorem body_run (b : Bool) (body : List Cell) (tail dst spare : List Cell)
    (valid : Cell.last ∉ body) :
    Runs rule (.body b) (orient b (body ++ tail) dst spare)
      (.body b) (orient b tail (body.reverse ++ dst) spare) body.length := by
  induction body generalizing dst with
  | nil => exact .refl _ _
  | cons c cs ih =>
    have good : c ≠ .last := fun eq => valid (eq ▸ List.mem_cons_self)
    have rest : Cell.last ∉ cs := fun mem => valid (List.mem_cons_of_mem _ mem)
    have h := (Control.copy_body (b:=b) (src:=cs ++ tail) (dst:=dst) (spare:=spare)
      good).trans (ih (c :: dst) rest)
    simpa only [List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append,
      List.length_cons, Nat.add_comm 1] using h

theorem record (first b : Bool) (todo done data : List Bool) (tail dst spare : List Cell) :
    Runs rule (startRecord first) (orient b (pack (b :: todo) done data ++ tail) dst spare)
      .next (orient b tail ((pack todo (b :: done) data).reverse ++ dst) spare)
      ((pack (b :: todo) done data).length+1) := by
  let body := bits done ++ .sep :: bits data
  let suffix := body ++ .last :: tail
  let copied := (bits todo).reverse ++ dst
  have valid : Cell.last ∉ body := by simp [body, bits]
  have h₀ := Control.enter (src:=bits todo ++ .mark :: suffix) (dst:=dst) (spare:=spare) first b
  have h₁ := todo_run b todo (.mark :: suffix) dst spare
  have h₂ := Control.copy_mark (b:=b) (src:=suffix) (dst:=copied) (spare:=spare)
  have h₃ := Control.insert_bit (b:=b) (src:=suffix) (dst:=.mark :: copied) (spare:=spare)
  have h₄ := body_run b body (.last :: tail) (.bit b :: .mark :: copied) spare valid
  have h₅ := Control.copy_last (b:=b) (src:=tail) (dst:=body.reverse ++ .bit b :: .mark :: copied)
    (spare:=spare)
  have opening : Cell.bit b :: (bits todo ++ .mark :: suffix) = pack (b :: todo) done data ++ tail := by
    simp [pack, suffix, body, bits, List.append_assoc]
  have ending : Cell.last :: (body.reverse ++ .bit b :: .mark :: copied) =
      (pack todo (b :: done) data).reverse ++ dst := by
    simp [pack, body, copied, bits, List.reverse_append, List.append_assoc]
  have steps := ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅
  rw [opening, ending] at steps
  apply steps.mono
  simp [body, pack, bits]
  omega

theorem drain (b : Bool) (src dst spare : List Cell) :
    Runs rule (.drain b) (orient b src dst spare) (afterDrain b)
      (orient b (dst.reverse ++ src) [] spare) (dst.length+1) := by
  induction dst generalizing src with
  | nil => exact Control.drain_empty
  | cons c cs ih =>
    have h := (Control.drain_cell (b:=b) (c:=c) (src:=src) (dst:=cs) (spare:=spare)).trans
      (ih (c :: src))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_left_comm 1] using h

/-- Reverse the one stream onto the source, then the zero stream. -/
theorem gather (zeros ones : List Cell) :
    Runs rule (.drain true) (store [] zeros.reverse ones.reverse)
      .start (store (zeros ++ ones) [] []) (zeros.length+ones.length+2) := by
  have onesRun := drain true [] ones.reverse zeros.reverse
  have zerosRun := drain false ones zeros.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at onesRun
  rw [List.reverse_reverse, List.length_reverse] at zerosRun
  have run := onesRun.trans zerosRun
  exact run.mono (by omega)

end BitTape.StableRadix
