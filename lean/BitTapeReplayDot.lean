module

public import BitTapeReplayRule
public import BitTapeScaleRunDot

@[expose] public section

/-! One mask computes and inserts the next accumulated bit, then
leaves the input coordinate at the same position for the next mask. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024
namespace Add
open ScaleRun (Block masks maskRow mask_cons mask_length masks_cons)
open ScaleMath (dot applyMasks)
variable {u m v : List Bool} {ms : Block}


theorem dot_scan (same : m.length=u.length) (acc t : Bool) (x z r a b o : L) :
    Runs rule (.dot acc)
      (bank (maskRow u ++ x) (.bit t::z) (maskRow m ++ r) a b o)
      .restore (bank (.last::x) z r ((bits u).reverse++a) ((maskRow m).reverse++b)
        (.bit (((List.zipWith (· && ·) m u).foldl Bool.xor acc) ^^ t)::o))
      (u.length+1) := by
  induction m generalizing u acc a b with
  | nil =>
    cases u with
    | nil => exact .one rfl (by intro c; cases c <;> rfl)
    | cons => simp at same
  | cons d m ih =>
    cases u with
    | nil => simp at same
    | cons s u =>
      have h := ih (Nat.succ.inj same) (acc ^^ (d && s)) (.bit s::a) (.bit d::b)
      simp only [mask_cons,List.cons_append,bits,List.map_cons,List.reverse_cons,
        List.append_assoc,List.length_cons,List.zipWith_cons_cons,List.foldl_cons]
      exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem restore_run (u : List Bool) (x z r a b o : L) :
    Runs rule .restore (bank x z r (bits u ++ .sep::a) b o)
      .select (bank ((bits u).reverse++x) z r (.sep::a) b o)
      (u.length+1) := by
  induction u generalizing x with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d u ih =>
    have h := ih (.bit d::x)
    simp only [bits,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem restore_payload (u : List Bool) (x z r a b o : L) :
    Runs rule .restore (bank (.last::x) z r ((bits u).reverse ++ .sep::a) b o)
      .select (bank (maskRow u ++ x) z r (.sep::a) b o)
      (u.length+1) := by
  have h := restore_run u.reverse (.last::x) z r a b o
  simpa only [maskRow,bits,List.map_reverse,List.reverse_reverse,List.length_reverse,
    List.append_assoc,List.cons_append,List.nil_append] using h

theorem dot_run (same : m.length=u.length) (t : Bool) (x z r a b o : L) :
    Runs rule .select (bank (maskRow u ++ x) (.bit t::z) (maskRow m ++ r) (.sep::a) b o)
      .select (bank (maskRow u ++ x) z r (.sep::a) ((maskRow m).reverse++b)
        (.bit (dot m u ^^ t)::o))
      (2*u.length+3) := by
  let s := bank (maskRow u ++ x) (.bit t::z) (maskRow m ++ r) (.sep::a) b o
  have f : Runs rule .select s (.dot false) s 1 := by
    unfold s
    cases m <;> exact .one rfl (by intro c; cases c <;> rfl)
  have d := dot_scan same false t x z r (.sep::a) b o
  have h := restore_payload u x z r a ((maskRow m).reverse++b) (.bit (dot m u ^^ t)::o)
  exact ((f.trans d).trans h).mono (by omega)

def updateBits (ms : Block) (u v : List Bool) :=
  List.zipWith Bool.xor (applyMasks ms u) v

theorem block_run (size : ms.length=v.length) (width : ∀ m∈ms, m.length=u.length) (x z r a b o : L) :
    Runs rule .select (bank (maskRow u ++ x) (maskRow v ++ z) (masks ms ++ r) (.sep::a) b o)
      .rewindMask (bank (maskRow u ++ x) (.last::z) r (.sep::a) ((masks ms).reverse++b)
        ((bits (updateBits ms u v)).reverse++o))
      (ms.length*(2*u.length+3)+1) := by
  induction ms generalizing v b o with
  | nil =>
    cases v with
    | nil =>
      rw [List.length_nil,Nat.zero_mul]
      exact .one rfl (by intro c; cases c <;> rfl)
    | cons => simp at size
  | cons m ms ih =>
    cases v with
    | nil => simp at size
    | cons t v =>
      have d := dot_run (width m List.mem_cons_self) t x (maskRow v++z) (masks ms ++ r) a b o
      have h := ih (Nat.succ.inj size) (fun m hm=>width m (List.mem_cons_of_mem _ hm))
        ((maskRow m).reverse++b) (.bit (dot m u ^^ t)::o)
      simp only [masks_cons,mask_cons,List.append_assoc,List.reverse_append,updateBits,
        applyMasks,List.map_cons,List.zipWith_cons_cons,bits,List.reverse_cons,List.cons_append,List.length_cons]
      exact (d.trans h).mono (by rw [Nat.succ_mul ms.length]; omega)

end Add
end BitTape.Replay
#print axioms BitTape.Replay.Add.block_run
