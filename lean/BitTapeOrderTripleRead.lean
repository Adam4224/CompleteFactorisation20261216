module

public import BitTapeOrderTripleInc

@[expose] public section

/-! Expand a retained binary counter into low-degree-first signed
coefficient records. The reverse scan emits a complete record per bit. -/
namespace BitTape.Order.Triples.Counter.Read
open BitTape.Order.Stream (L record word)

inductive Stack where
  | raw | back | out
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.raw,.back,.out}
  complete i := by cases i <;> simp

inductive PC where
  | scan | emit | digit (b : Bool) | sign | done
  deriving Fintype, DecidableEq

def store (x t o : L) : Store Stack Cell
  | .raw => x
  | .back => t
  | .out => o

def rule : Rule Stack Cell PC
  | .scan,v =>
    match v .raw with
    | some c => (.scan,fun | .raw => .pop | .back => .push c | _ => .stay)
    | none => (.emit,fun _=>.stay)
  | .emit,v =>
    match v .back with
    | some (.bit c) => (.digit c,fun | .raw => .push (.bit c) | .back => .pop | .out => .push .last)
    | _ => (.done,fun _=>.stay)
  | .digit b,_ => (.sign,fun i=>if i=.out && b then .push (.bit true) else .stay)
  | .sign,_ => (.emit,fun i=>if i=.out then .push (.bit false) else .stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem scan (x t : L) :
    Runs rule .scan (store x t []) .emit (store [] (x.reverse++t) []) (x.length+1) := by
  induction x generalizing t with
  | nil => exact Runs.one rfl (fun _=>rfl)
  | cons a x ih =>
    have h : Runs rule .scan (store (a::x) t []) .scan (store x (a::t) []) 1 :=
      Runs.one rfl (fun i=>by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using h.trans (ih (a::t))

private theorem emit_one (b : Bool) (x y z : L) :
    Runs rule .emit (store x (.bit b::y) z) .emit (store (.bit b::x) y (record (b.toNat:ℤ)++z)) 3 := by
  let temp : L := if b then .bit true :: .last :: z else .last :: z
  have step : Runs rule .emit (store x (.bit b::y) z) (.digit b) (store (.bit b::x) y (.last::z)) 1 :=
    Runs.one rfl (fun i=>by cases i <;> rfl)
  have value : Runs rule (.digit b) (store (.bit b::x) y (.last::z)) .sign (store (.bit b::x) y temp) 1 := by
    cases b <;> exact Runs.one rfl (fun i=>by cases i <;> rfl)
  have done : Runs rule .sign (store (.bit b::x) y temp) .emit
      (store (.bit b::x) y (.bit false::temp)) 1 := Runs.one rfl (fun i=>by cases i <;> rfl)
  have eq : record (b.toNat:ℤ)++z=.bit false::temp := by
    cases b
    · change record 0++z=_
      rw [show record 0=[.bit false,.last] by decide]
      rfl
    · change record 1++z=_
      rw [show record 1=[.bit false,.bit true,.last] by decide]
      rfl
  rw [eq]
  exact (step.trans value).trans done

private theorem emit (r : List Bool) (x o : L) :
    Runs rule .emit (store x (bits r) o) .done
      (store ((bits r).reverse++x) [] (word (r.reverse.map (fun b : Bool=>(b.toNat:ℤ)))++o))
      (3*r.length+1) := by
  induction r generalizing x o with
  | nil => exact Runs.one rfl (fun _=>rfl)
  | cons b r ih =>
    have h := (emit_one b x (bits r) o).trans (ih (.bit b::x) (record (b.toNat:ℤ)++o))
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.map_append,List.map_nil,Stream.word_append,Stream.word_cons,Stream.word_nil,List.append_nil,List.length_cons]
    refine h.mono ?_
    rw [Nat.mul_add,Nat.mul_one]
    omega

def price (d : ℕ) : ℕ := 4*d+2

theorem runs (d i : ℕ) :
    Runs rule .scan (store (counter d i) [] []) .done
      (store (counter d i) [] (word (PublicSquareSeedCounter.digits d i))) (price d) := by
  let xs := BitXHeap.encode d i
  have c : counter d i=bits xs := by rw [counter,Mod.Update.low_eq]
  have h := scan (counter d i) []
  have t := emit xs.reverse [] []
  have rev : bits xs.reverse=(bits xs).reverse := by simp [bits]
  rw [rev,List.reverse_reverse,List.reverse_reverse,List.length_reverse,digits_encode] at t
  simp only [List.append_nil,counter_length] at h t
  rw [←c] at t
  have g := h.trans t
  change Runs rule .scan _ .done _ (d+1+(3*xs.length+1)) at g
  rw [show xs.length=d from BitXHeap.encode_length _ _] at g
  exact g.mono (by unfold price; omega)

end BitTape.Order.Triples.Counter.Read
#print axioms BitTape.Order.Triples.Counter.Read.runs
