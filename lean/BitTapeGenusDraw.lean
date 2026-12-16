module

public import BitTapeGenusTrial
public import BitTapeDrawBlock

@[expose] public section

/-! Draw eight bits per binary digit of the modulus. The finite control
emits the preorder encoding of each bit before asking for the next one. -/
namespace BitTape.Genus.Sample
open BitXCode (T num)
open TreeIO (word)
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

inductive I where
  | n | param | out | flag | aux | buf
  deriving DecidableEq

instance : Fintype I := ⟨{.n,.param,.out,.flag,.aux,.buf},by intro i;cases i <;> simp⟩

inductive PC where
  | count | read (i : Fin 9) | digit (i : Fin 9) (b : Bool) | more (i : Fin 9) | last (i : Fin 9)
  | restore | reverse | load | prepend | done
  deriving Fintype, DecidableEq

def bank {α : Type} (n p x f a y : α) : I → α
  | .n => n
  | .param => p
  | .out => x
  | .flag => f
  | .aux => a
  | .buf => y

def emit (q : PC) (b : Bool) : Bool × (Bool → PC × (I → Cmd Cell)) :=
  Draw.pureStep q (bank .stay .stay .stay .stay .stay (.push (.bit b)))

def rule : Draw.Rule I Cell PC
  | .count,v =>
    match v .n with
    | some c => Draw.pureStep (.read 8) (bank .pop .stay .stay .stay (.push c) .stay)
    | none => emit .restore true
  | .read i,_ =>
    if i.val=0 then Draw.idle .count
    else (true,fun b => (.digit ⟨i.val-1,by omega⟩ b,bank .stay .stay .stay .stay .stay (.push (.bit false))))
  | .digit i b,_ => if b then emit (.more i) false else emit (.read i) true
  | .more i,_ => emit (.last i) true
  | .last i,_ => emit (.read i) true
  | .restore,v =>
    match v .aux with
    | some c => Draw.pureStep .restore (bank (.push c) .stay .stay .stay .pop .stay)
    | none => Draw.idle .reverse
  | .reverse,v =>
    match v .buf with
    | some c => Draw.pureStep .reverse (bank .stay .stay (.push c) .stay .stay .pop)
    | none => Draw.idle .load
  | .load,v =>
    match v .param with
    | some c => Draw.pureStep .load (bank .stay .pop .stay .stay (.push c) .stay)
    | none => Draw.idle .prepend
  | .prepend,v =>
    match v .aux with
    | some c => Draw.pureStep .prepend (bank .stay (.push c) (.push c) .stay .pop .stay)
    | none => Draw.pureStep .done (bank .stay .stay (.push (.bit false)) (.push (.bit true)) .stay .stay)
  | .done,_ => Draw.idle .done

abbrev Run := Draw.Runs rule
def st (n p x f a y : List Bool) := bank (bits n) (bits p) (bits x) (bits f) (bits a) (bits y)
def enc : List Bool → List Bool
  | [] => []
  | b::w => false::(word (.bit b) ++ enc w)

theorem cat (w t : List Bool) : enc (w++t) = enc w ++ enc t := by
  induction w <;> simp [enc, *]

theorem code (w : List Bool) : word (.bits w) = enc w ++ [true] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change word (.pair (.bit b) (.bits w)) = _
    simp [word,ih,enc]

theorem eight (n p a w y : List Bool) (h : w.length<9) :
    Run (.read ⟨w.length,h⟩) (st n p [] [] a y) .count
      (st n p [] [] a ((enc w).reverse++y)) w (4*w.length+1) := by
  induction w generalizing y with
  | nil => exact .single false rfl
  | cons b w ih =>
    let j : Fin 9 := ⟨w.length,by simp at h;omega⟩
    have take : Run (.read ⟨(b::w).length,h⟩) (st n p [] [] a y) (.digit j b)
        (st n p [] [] a (false::y)) [b] 1 :=
      .one b rfl rfl (by intro i;cases i <;> rfl)
    cases b
    · have z : Run (.digit j false) (st n p [] [] a (false::y)) (.read j)
          (st n p [] [] a (true::false::y)) [] 1 :=
        .one false rfl rfl (by intro i;cases i <;> rfl)
      simp only [enc,T.bit,Bool.false_eq_true,ite_false,word,
        List.reverse_cons,List.append_assoc,List.length_cons,List.cons_append,List.nil_append]
      exact ((take.trans z).trans (ih _ j.isLt)).mono (by simp;omega)
    · have u : Run (.digit j true) (st n p [] [] a (false::y)) (.more j)
          (st n p [] [] a (false::false::y)) [] 1 :=
        .one false rfl rfl (by intro i;cases i <;> rfl)
      have v : Run (.more j) (st n p [] [] a (false::false::y)) (.last j)
          (st n p [] [] a (true::false::false::y)) [] 1 :=
        .one false rfl rfl (by intro i;cases i <;> rfl)
      have z : Run (.last j) (st n p [] [] a (true::false::false::y)) (.read j)
          (st n p [] [] a (true::true::false::false::y)) [] 1 :=
        .one false rfl rfl (by intro i;cases i <;> rfl)
      simp only [enc,T.bit,ite_true,word,
        List.reverse_cons,List.append_assoc,List.length_cons,List.cons_append,List.nil_append]
      exact ((((take.trans u).trans v).trans z).trans (ih _ j.isLt)).mono (by simp;omega)

end BitTape.Genus.Sample
#print axioms BitTape.Genus.Sample.eight
