module

public import SmallFactorFairBlocks

@[expose] public section

/-! Astra 6.2. Only one eight-word tuple and the first successful divisor
are carried between trials. The comparison includes the exact unused suffix. -/
noncomputable section
namespace SmallFactorStreamedTrials
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw SmallFactorFairBlocks
open KalaiExactCoin LiteralClassVector SmallFactorBranch GuardedCantorRecognition

abbrev Input (α : Type*) := List Bool→Option (α×List Bool)

def ret (x : α) : Input α := fun w=>some (x,w)
def thenRead (p : Input α) (f : α→Input β) : Input β := fun w=>
  match p w with
  | none=>none
  | some (v,rest)=>f v rest

def transform (p : Input α) (f : α→β) := thenRead p (fun x=>ret (f x))

theorem read_bind (r : Reader α) (f : α→Reader β) :
    (r.bind f).read=thenRead r.read (fun x=>(f x).read) := by
  funext w;exact execute_bind r f w

theorem read_map (r : Reader α) (f : α→β) :
    (mapped r f).read=transform r.read f := read_bind _ _

def digitInput (k : ℕ) : Input (Fin (2^k)) :=
  transform (readWord k) (fun v=>⟨value k v,value_lt k v⟩)

def tuple (p : Input α) : (n : ℕ)→Input (Fin n→α)
  | 0=>ret Fin.elim0
  | n+1=>thenRead p (fun x=>transform (tuple p n) (pack n x))

theorem digit_agrees (k : ℕ) : (digit k).read=digitInput k := by
  rw [digit,read_map,show (FairKalaiIndex.word k).read=readWord k from funext (FairKalaiIndex.word_read k)]
  rfl

theorem tuple_agrees (r : Reader α) (n : ℕ) : (vector r n).read=tuple r.read n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [vector,tuple,read_bind,read_map,ih]

def scan (p : Input α) (test : α→Option β) : ℕ→Option β→Input (Option β)
  | 0,held=>ret held
  | n+1,held=>thenRead p fun x=>
    match held with
    | some b=>scan p test n (some b)
    | none=>scan p test n (test x)

def result (test : α→Option β) (n : ℕ) (held : Option β) (t : Fin n→α) :=
  match held with
  | some b=>some b
  | none=>first test n t

theorem scan_agrees (p : Input α) (test : α→Option β) (n : ℕ) (held : Option β) :
    transform (tuple p n) (result test n held)=scan p test n held := by
  induction n generalizing held with
  | zero=>cases held <;> rfl
  | succ n ih=>
    funext w
    cases h : p w with
    | none=>simp [tuple,transform,thenRead,scan,h]
    | some pair=>
      obtain ⟨x,rest⟩:=pair
      cases held with
      | some b=>
        have recursive_eq:=congrFun (ih (some b)) rest
        cases h' : tuple p n rest with
        | none=>simpa [tuple,scan,thenRead,transform,h,h'] using recursive_eq
        | some pair=>
          obtain ⟨v,tail⟩:=pair
          simpa [tuple,scan,thenRead,transform,h,h',ret,result] using recursive_eq
      | none=>
        have recursive_eq:=congrFun (ih (test x)) rest
        cases found : test x <;> cases h' : tuple p n rest with
        | none=>simpa [tuple,scan,thenRead,transform,h,h',found] using recursive_eq
        | some pair=>
          obtain ⟨v,tail⟩:=pair
          simpa [tuple,scan,thenRead,transform,h,h',ret,result,first,pack,found] using recursive_eq

def physical (a y L : ℕ) [NeZero a] [Fact (1<a)] : Input (Option (Divisor a)) :=
  scan (tuple (digitInput a.size) 8) (checked a (cutoff y)) (SmallPart.trials (cutoffBits y) L) none

theorem agrees (a y L : ℕ) [NeZero a] [Fact (1<a)] :
    (mapped (block a y L) (split a y L)).read=physical a y L := by
  rw [read_map,SmallFactorFairBlocks.block,tuple_agrees,tuple_agrees,digit_agrees]
  exact scan_agrees _ _ _ none

end SmallFactorStreamedTrials
set_option linter.hashCommand false in
#print axioms SmallFactorStreamedTrials.agrees
