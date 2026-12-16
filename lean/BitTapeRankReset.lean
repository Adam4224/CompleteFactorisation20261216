module

public import BitTapeRankStep
public import BitTapeRadix
public import BitTapeLink

@[expose] public section

/-! Return each sorted key to low-bit order. The payload is unchanged.
No key width or end position is compiled into the control. -/
namespace BitTape.Rank.Reset
open StableRadix (Stack store)
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

inductive State where
  | start | key | place | sep | data | rewind | done
  deriving DecidableEq
instance : Fintype State :=
  ⟨{.start,.key,.place,.sep,.data,.rewind,.done},by intro j;cases j <;> simp⟩

def cmd (a b c : Cmd Cell) : Stack → Cmd Cell
  | .src => a
  | .zero => b
  | .one => c

def code : Rule Stack Cell State
  | .start,v => match v .src with
    | some _ => (.key,cmd .pop .stay .stay)
    | _ => (.rewind,fun _=>.stay)
  | .key,v => match v .src with
    | some (.bit b) => (.key,cmd .pop (.push (.bit b)) .stay)
    | _ => (.place,cmd .pop .stay .stay)
  | .place,v => match v .zero with
    | some a => (.place,cmd .stay .pop (.push a))
    | _ => (.sep,cmd .stay .stay (.push .mark))
  | .sep,_ => (.data,cmd .stay .stay (.push .sep))
  | .data,v => match v .src with
    | some (.bit b) => (.data,cmd .pop .stay (.push (.bit b)))
    | _ => (.start,cmd .pop .stay (.push .last))
  | .rewind,v => match v .one with
    | some a => (.rewind,cmd (.push a) .stay .pop)
    | _ => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped code .done := fun _=>rfl

theorem read (x : List Bool) (s t d : L) :
    Runs code .key (store (bits x++(.sep::s)) t d) .place
      (store s ((bits x).reverse++t) d) (x.length+1) := by
  induction x generalizing t with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b x ih =>
    have h : Runs code .key (store (bits (b::x)++(.sep::s)) t d) .key
        (store (bits x++(.sep::s)) (.bit b::t) d) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [bits,Nat.one_add] using h.trans (ih _)

theorem place (t s d : L) :
    Runs code .place (store s t d) .data
      (store s [] (.sep::.mark::(t.reverse++d))) (t.length+2) := by
  induction t generalizing d with
  | nil =>
    have h : Runs code .place (store s [] d) .sep (store s [] (.mark::d)) 1 :=
      .one rfl (by intro j;cases j <;> rfl)
    exact h.trans (.one rfl (by intro j;cases j <;> rfl))
  | cons a t ih =>
    have h : Runs code .place (store s (a::t) d) .place
        (store s t (a::d)) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [Nat.one_add] using h.trans (ih _)

theorem data (x : List Bool) (s d : L) :
    Runs code .data (store (bits x++(.last::s)) [] d) .start
      (store s [] (.last::((bits x).reverse++d))) (x.length+1) := by
  induction x generalizing d with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b x ih =>
    have h : Runs code .data (store (bits (b::x)++(.last::s)) [] d) .data
        (store (bits x++(.last::s)) [] (.bit b::d)) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [bits,Nat.one_add] using h.trans (ih _)

theorem rewind (x s : L) :
    Runs code .rewind (store s [] x) .done (store (x.reverse++s) [] []) (x.length+1) := by
  induction x generalizing s with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b x ih =>
    have h : Runs code .rewind (store s [] (b::x)) .rewind
        (store (b::s) [] x) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [Nat.one_add] using h.trans (ih _)

theorem one (w k : ℕ) (x : List Bool) (s d : L) :
    Runs code .start (store (ready w (k,x)++s) [] d) .start
      (store s [] ((incoming w (k,x)).reverse++d)) (2*w+x.length+5) := by
  have h : Runs code .start (store (ready w (k,x)++s) [] d) .key
      (store (bits (high k w)++(.sep::(bits x++(.last::s)))) [] d) 1 := by
    simp only [ready,BitTape.stage,pack,digits,bits,List.map_nil,List.nil_append,
      List.cons_append,List.append_assoc,List.singleton_append]
    exact .one rfl (by intro j;cases j <;> rfl)
  have p := h.trans (read _ _ _ _)
  rw [List.append_nil] at p
  have q := (p.trans (place _ _ _)).trans (data _ _ _)
  rw [List.reverse_reverse,List.length_reverse,len_bits,
    show (high k w).length=w by simp [high,low]] at q
  apply Runs.mono (a:=1+(w+1)+(w+2)+(x.length+1))
  · simpa [incoming,BitTape.stage,high,low,pack,bits,digits] using q
  · omega

theorem walk (w : ℕ) (xs : List Row) (d : L) :
    Runs code .start (store (output w xs) [] d) .start
      (store [] [] ((input w xs).reverse++d)) ((input w xs).length + xs.length*(w+2)) := by
  induction xs generalizing d with
  | nil => simp [input,output,BitTape.block];exact Runs.refl _ _
  | cons x xs ih =>
    change Runs code .start (store (ready w x++output w xs) [] d) .start
      (store [] [] ((incoming w x++input w xs).reverse++d))
      ((incoming w x++input w xs).length + (x::xs).length*(w+2))
    rw [List.reverse_append,List.append_assoc,List.length_append,List.length_cons,Nat.succ_mul xs.length]
    apply ((one w x.1 x.2 _ _).trans (ih _)).mono
    rw [incoming,length_stage]
    omega

theorem run (w : ℕ) (xs : List Row) :
    Runs code .start (store (output w xs) [] []) .done (store (input w xs) [] [])
      (2*(input w xs).length + xs.length*(w+2)+2) := by
  have t := walk w xs []
  rw [List.append_nil] at t
  have h : Runs code .start (store [] [] (input w xs).reverse) .rewind
      (store [] [] (input w xs).reverse) 1 := .one rfl (by intro j;cases j <;> rfl)
  have z := (t.trans h).trans (rewind _ _)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at z
  exact z.mono (by omega)

end BitTape.Rank.Reset
#print axioms BitTape.Rank.Reset.run
