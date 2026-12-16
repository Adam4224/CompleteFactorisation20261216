module

public import BitTapeOrderLiftIter

@[expose] public section

/-! Generating fixed constants on the tape. The order degree is read
from the coefficient list, including when no lift iteration is needed. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


open BitTape.Order.Stream.Horner (zeros)

def countedZeros := Stream.Convolution.binding.subcall (Stream.Horner.action .zeros)

theorem countedZeros_exec (l : Word) :
    countedZeros.Exec (bank [] (word l) []) (bank [] (word l) (word (zeros l.length)))
      (2*(word l).length+l.length+2) := by
  apply Stream.Convolution.binding.subrun (Stream.Horner.zero_exec l [])
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i e; cases i <;> cases e

def init (a : ℤ) (j : Slot) :=
  (((call countedZeros 31 0 j).seq (tick j .pop)).seq (tick j .pop)).seq (lit j (record a))

theorem init_exec (a : ℤ) (l : Word) (pos : 0<l.length) (j : Slot) (m : Mem)
    (h : Apart 31 0 j := by decide)
    (e : m 31=[] := by rfl) (f : m 0=word l := by rfl) (g : m j=[] := by rfl) :
    (init a j).Exec m (put m j (word (initial l.length a)))
      (2*(word l).length+l.length+2*width a+10) := by
  let r := word (zeros (l.length-1))
  have e₁ : word (zeros l.length) = .bit false:: .last ::r := by
    unfold r
    cases e : l.length with
    | zero => omega
    | succ n =>
      simp only [Nat.succ_sub_one,zeros,List.replicate_succ,Stream.word_cons]
      rfl
  have e₂ : word (initial l.length a) = record a ++ r := by
    unfold r
    cases e : l.length with
    | zero => omega
    | succ n => rfl
  have start := store (countedZeros_exec l) 31 0 j m h e f g
  rw [e₁] at start
  have b := tick_run j (put m j (.bit false::.last::r)) .pop (.bit false::.last::r) (by simp [put])
  have c := tick_run j (put (put m j (.bit false::.last::r)) j (.last::r)) .pop (.last::r)
    (by simp [put])
  have d := literal j (put (put (put m j (.bit false::.last::r)) j (.last::r)) j r)
    (record a) r (by simp [put])
  have eq : put (put (put (put m j (.bit false::.last::r)) j (.last::r)) j r) j (record a++r) =
      put m j (word (initial l.length a)) := by
    funext t; by_cases et : t=j <;> simp [put,et,e₂]
  rw [eq,Stream.record_length] at d
  apply (((start.seq b).seq c).seq d).mono
  omega

def publicIn (l w c : Word) (s : Triple) (t : L) : Mem :=
  put (put (put (put (put (put (put (fun _ => []) 0 (word l)) 1 (word w)) 2 (word c))
    3 (term s.1)) 4 (word s.2.1)) 5 (word s.2.2)) 29 t

def prepare := ((lit 9 (term 2)).seq (lit 10 (term (-1)))).seq (init 2 11)

theorem prepare_exec (l w c : Word) (s : Triple) (t : L) (pos : 0<l.length) :
    prepare.Exec (publicIn l w c s t) (before l w c s t)
      (2*(word l).length+l.length+30) := by
  let m := publicIn l w c s t
  let m1 := put m 9 (term 2)
  let m2 := put m1 10 (term (-1))
  have a := literal 9 m (term 2)
  have b := literal 10 m1 (term (-1))
  have d := init_exec 2 l pos 11 m2
  have eq : put m2 11 (word (initial l.length 2)) = before l w c s t := by
    funext i; fin_cases i <;> rfl
  rw [eq] at d
  have h := (a.seq b).seq d
  have two : (term 2).length=3 := rfl
  have neg : (term (-1)).length=2 := rfl
  have wt : width 2=3 := rfl
  exact h.mono (by omega)

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.prepare_exec
