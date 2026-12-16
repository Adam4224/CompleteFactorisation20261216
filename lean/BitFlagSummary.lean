module

public import BitFlagEvaluation
public import BitFlagAtom

@[expose] public section

/-! Astra 6.2. Evaluate the sign and the weighted occurrence count of
one reached row without expanding the multiplicities. -/
namespace BitFlagSummary
open BitSparsePaidFold BitFlagLists
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open NativeMixedLedger (Family FieldSlot)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def negative {d : ℕ} (F : FieldIncidences.Form d) (xs : Word) :
    Paid ((xs.filter fun a=>LiteralPublicFlags.evaluation F a.point.1 a.point.2<0).length)
      (xs.length*((d+1)*(4*d+22)+7)+1) :=
  match xs with
  | [] => by simpa using charge 0 1
  | a::tl => by
    let p := BitFlagEvaluation.value F a.point
    let q := negative F tl
    refine ⟨if p.value<0 then q.value+1 else q.value,p.work+q.work+6,?_,?_⟩
    · rw [p.agrees,q.agrees]
      by_cases h : LiteralPublicFlags.evaluation F a.point.1 a.point.2<0 <;> simp [h]
    · have hp := p.fits; have hq := q.fits
      simp only [List.length_cons,Nat.succ_mul]; nlinarith only [hp,hq]

def counts {d : ℕ} (F : FieldIncidences.Form d) (xs : Records) :=
  xs.map fun w=>w.1.2*(w.2.filter fun a=>LiteralPublicFlags.evaluation F a.point.1 a.point.2<0).length

def fee (A d : ℕ) (w : (ℕ×ℕ)×Word) :=
  w.2.length*((d+1)*(4*d+22)+7)+1+BitFlagAtom.wordBill A (max w.2.length.size w.1.2.size)+6

def sign {d : ℕ} (F : FieldIncidences.Form d) (A : ℕ) (xs : Records) :
    Paid ((counts F xs).sum) (sumPrice (fee A d) xs+1) :=
  match xs with
  | [] => by simpa [sumPrice,counts] using charge 0 1
  | w::tl => by
    let p := negative F w.2
    let q := sign F A tl
    let pay := BitFlagAtom.wordBill A (max w.2.length.size w.1.2.size)
    refine ⟨BitPublicOrderClock.orderedProduct w.1.2 p.value+q.value,p.work+q.work+pay+6,?_,?_⟩
    · rw [p.agrees,q.agrees,BitPublicOrderClock.ordered_value]; simp only [counts,List.map_cons,List.sum_cons]
    · have hp := p.fits; have hq := q.fits
      simp only [fee,sumPrice,List.map_cons,List.sum_cons,pay] at hq ⊢; omega

def occFee (A : ℕ) (w : (ℕ×ℕ)×Word) := 3*w.2.length+BitFlagAtom.wordBill A (max w.2.length.size w.1.2.size)+8

def occurrences (A : ℕ) (xs : Records) :
    Paid (LiteralPublicFlags.occurrenceCount xs) (sumPrice (occFee A) xs+1) :=
  match xs with
  | [] => by simpa [LiteralPublicFlags.occurrenceCount,sumPrice] using charge 0 1
  | w::tl => by
    let q := occurrences A tl
    refine ⟨BitPublicOrderClock.orderedProduct w.1.2 w.2.length+q.value,occFee A w+q.work,?_,?_⟩
    · rw [q.agrees,BitPublicOrderClock.ordered_value]; simp only [LiteralPublicFlags.occurrenceCount,List.map_cons,List.sum_cons]
    · have h := q.fits; simp only [sumPrice,List.map_cons,List.sum_cons] at h ⊢; omega

theorem sign_value {N k : ℕ} (F : Family N k) (j : FieldSlot k) (A : ℕ) (rs : Records) :
    (sign (F.proposal j).form A rs).value=LiteralPublicFlags.signCount F j rs := (sign _ _ _).agrees

end BitFlagSummary
set_option linter.hashCommand false in
#print axioms BitFlagSummary.sign_value
