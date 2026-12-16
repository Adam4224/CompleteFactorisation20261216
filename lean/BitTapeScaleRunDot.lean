module

public import BitTapeScaleRunCore
public import BitTapeScaleMath

@[expose] public section

/-! One dot product visits both bit lists in lockstep. At the
terminator it emits one bit and restores the input payload. -/
namespace BitTape.ScaleRun
set_option autoImplicit false
set_option maxRecDepth 4096

open ScaleMath (dot applyMasks)
variable {m z : List Bool}

theorem mask_cons (u : Bool) (t : List Bool) :
    maskRow (u::t) = .bit u :: maskRow t := rfl

@[simp] theorem mask_length (m : List Bool) : (maskRow m).length=m.length+1 := by
  simp [maskRow,bits]

theorem dot_scan (same : m.length=z.length) (acc : Bool) (x r a b o y : List Cell) :
    Runs rule (.dot acc) (bank (maskRow z ++ x) (maskRow m ++ r) a b o y)
      .restore (bank (.last::x) r ((bits z).reverse++a) ((maskRow m).reverse++b)
        (.bit ((List.zipWith (· && ·) m z).foldl Bool.xor acc)::o) y)
      (z.length+1) := by
  induction m generalizing z acc a b with
  | nil =>
    cases z with
    | nil => exact .one rfl (by intro c; cases c <;> rfl)
    | cons => simp at same
  | cons d m ih =>
    cases z with
    | nil => simp at same
    | cons u z =>
      have h := ih (Nat.succ.inj same) (acc ^^ (d && u)) (.bit u::a) (.bit d::b)
      simp only [mask_cons,List.cons_append,bits,List.map_cons,List.reverse_cons,
        List.append_assoc,List.length_cons,List.zipWith_cons_cons,List.foldl_cons]
      exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem restore_run (z : List Bool) (x r a b o y : List Cell) :
    Runs rule .restore (bank x r (bits z ++ .sep::a) b o y)
      .select (bank ((bits z).reverse++x) r (.sep::a) b o y)
      (z.length+1) := by
  induction z generalizing x with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d z ih =>
    have h := ih (.bit d::x)
    simp only [bits,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem restore_payload (z : List Bool) (x r a b o y : List Cell) :
    Runs rule .restore (bank (.last::x) r ((bits z).reverse ++ .sep::a) b o y)
      .select (bank (maskRow z ++ x) r (.sep::a) b o y)
      (z.length+1) := by
  have h := restore_run z.reverse (.last::x) r a b o y
  simpa only [maskRow,bits,List.map_reverse,List.reverse_reverse,List.length_reverse,
    List.append_assoc,List.cons_append,List.nil_append] using h

theorem dot_run (same : m.length=z.length) (x r a b o y : List Cell) :
    Runs rule .select (bank (maskRow z ++ x) (maskRow m ++ r) (.sep::a) b o y)
      .select (bank (maskRow z ++ x) r (.sep::a) ((maskRow m).reverse++b)
        (.bit (dot m z)::o) y)
      (2*z.length+3) := by
  let s := bank (maskRow z ++ x) (maskRow m ++ r) (.sep::a) b o y
  have f : Runs rule .select s (.dot false) s 1 := by
    unfold s
    cases m <;> exact .one rfl (by intro c; cases c <;> rfl)
  have d := dot_scan same false x r (.sep::a) b o y
  have h := restore_payload z x r a ((maskRow m).reverse++b) (.bit (dot m z)::o) y
  exact ((f.trans d).trans h).mono (by omega)

theorem block_run (ms : Block) (width : ∀ m∈ms, m.length=z.length) (x r a b o y : List Cell) :
    Runs rule .select (bank (maskRow z ++ x) (masks ms ++ r) (.sep::a) b o y)
      .finish (bank (maskRow z ++ x) r (.sep::a) ((masks ms).reverse++b)
        ((bits (applyMasks ms z)).reverse++o) y)
      (ms.length*(2*z.length+3)+1) := by
  induction ms generalizing b o with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .one rfl (by intro c; cases c <;> rfl)
  | cons m ms ih =>
    have d := dot_run (width m List.mem_cons_self) x (masks ms ++ r) a b o y
    have h := ih (fun m hm=>width m (List.mem_cons_of_mem _ hm)) ((maskRow m).reverse++b)
      (.bit (dot m z)::o)
    simp only [masks_cons,List.append_assoc,List.reverse_append,applyMasks,List.map_cons,
      bits,List.reverse_cons,List.cons_append,List.length_cons]
    exact (d.trans h).mono (by rw [Nat.succ_mul ms.length]; omega)

end BitTape.ScaleRun
#print axioms BitTape.ScaleRun.dot_run
#print axioms BitTape.ScaleRun.block_run
