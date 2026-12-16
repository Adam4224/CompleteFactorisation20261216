module

public import BitPublicModularClock
public import LiteralCompletedBackend

@[expose] public section

/-! Astra 6.2. The clocked public reconstruction consumes the actual
sparse dependency and its selected archive. -/
namespace BitPublicBackendClock

open MainInternalChildLoop (Outcome)
open BitPublicOrderClock (Run width scaleRun scale_value productRun product_value)
open BitPublicModularClock
open LiteralPublicOrder (Word initial)
open NativeInitializedField (Proposal)
open NativeMixedLedger NativeObservedArchive
open LiteralPublicRational (Entry code)

set_option maxHeartbeats 7500000
set_option maxRecDepth 24000

def combineRun (A : ℕ) : List Entry→Run (List Entry)
  | [] => ([],A+1)
  | p::ps =>
    let next := combineRun A ps
    match next.1 with
    | [] => ([p],next.2+(A+1))
    | q::qs =>
      let left := code p.1
      let right := code q.1
      let compare := 64*(A+1)*(left.size+right.size+1)^2
      if left=right then
        ((p.1,p.2+q.2)::qs,next.2+compare+BitPublicOrderClock.addTicks A p.2 q.2)
      else (p::q::qs,next.2+compare)

theorem combine_value (A : ℕ) (xs : List Entry) :
    (combineRun A xs).1=LiteralPublicRational.combine xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [combineRun,LiteralPublicRational.combine,ih]
    cases LiteralPublicRational.combine xs with
    | nil => rfl
    | cons q qs =>
      by_cases h : code p.1=code q.1
      · simp only [if_pos h]
      · simp only [if_neg h]

def keyWidths (entries : List Entry) : ℕ :=
  entries.foldl (fun w p=>max w (code p.1).size) 1

def rationalRun {N : ℕ} (A : ℕ) (r : FifthSignedSourceWord.RationalKey→ZMod N)
    (entries : List Entry) : Run (Outcome N (ZMod N)) :=
  let sorted := LiteralPublicRational.sorted entries
  let merged := combineRun A sorted
  let value := rationalFold A r merged.1 1
  let a := keyWidths entries
  let t := entries.length
  (value.1,value.2+merged.2+512*(A+1)*(t+1)*(t.size+1)*(a+1)^2)

theorem rational_value {N : ℕ} (A : ℕ) (pos : 0<N) (r : FifthSignedSourceWord.RationalKey→ZMod N)
    (entries : List Entry) :
    (rationalRun A r entries).1=LiteralPublicRationalEval.run r entries := by
  simp only [rationalRun,LiteralPublicRationalEval.run,LiteralPublicRational.grouped,combine_value,
    rationalFold_value _ pos]

def atomsRun (A : ℕ) (a : ℤ) :
    List MainInternalRequestLoop.Atom→Run (List Word)
  | [] => ([],A+1)
  | x::xs =>
    let word := LiteralPhysicalFieldData.atomWord a x
    let coefficient := scaleRun A a word
    let tail := atomsRun A a xs
    (coefficient.1::tail.1,coefficient.2+tail.2+
      BitPublicOrderClock.mulTicks A a (x.point.1:ℤ)+16*(A+1)*(width (x.point.2:ℤ)+1))

theorem atoms_value (A : ℕ) (a : ℤ) (xs : List MainInternalRequestLoop.Atom) :
    (atomsRun A a xs).1=xs.map (fun x=>LiteralPublicOrder.scale a (LiteralPhysicalFieldData.atomWord a x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [atomsRun,List.map_cons,scale_value,ih]

def productsOn {N n : ℕ} (A : ℕ) (P : Proposal N n) (low : Word) (rs : PrivateWordProduct.Records) :
    Run (Word×Word) :=
  let xs := LiteralPhysicalFieldData.copies rs
  let first := atomsRun A P.A xs
  let second := xs.map (fun _=>initial low.length P.A)
  let one := initial low.length 1
  let p := productRun A low first.1 one
  let v := productRun A low second one
  ((p.1,v.1),first.2+p.2+v.2+
    64*(A+1)*(low.length+1)*(xs.length+rs.length+1)*(width P.A+1))

theorem products_value {N n : ℕ} (A : ℕ) (P : Proposal N n) (rs : PrivateWordProduct.Records) :
    (productsOn A P (LiteralPhysicalFieldData.low P) rs).1=LiteralPhysicalFieldData.products P rs := by
  simp only [productsOn,LiteralPhysicalFieldData.products,LiteralPhysicalFieldData.product,atoms_value,product_value]

variable {N raw k : ℕ}

def fieldRun (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) (j : FieldSlot k) : Run (Outcome N (ZMod N)) :=
  let P := F.proposal j
  let low := LiteralPhysicalFieldData.low P
  let reports := ids.flatMap (archive.fieldRecord j)
  let uv := productsOn A P low reports
  let ans := answerRun A low uv.1.1 uv.1.2 ((P.A:ZMod N)*P.m)
  let n := low.length
  let w := BitArchiveProductCost.mass low
  let visits := archive.privateRows.length+archive.pivotRows.length+1
  (ans.1,uv.2+ans.2+unitTicks A N+
    256*(A+1)*(n+1)^4*(w.size+width P.A+1)^2+
    64*(A+1)*(ids.length+1)*visits+64*(A+1)*(reports.length+1))

theorem field_value (A : ℕ) (pos : 0<N) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) (j : FieldSlot k) :
    (fieldRun A archive F ids j).1=LiteralArchiveSquare.fieldRows archive F ids j := by
  simp only [fieldRun,LiteralArchiveSquare.fieldRows,answer_value _ pos,products_value]

def itineraryRun (A : ℕ) (archive : Archive raw k) (F : Family N k) (ids : List archive.Row) :
    List (FieldSlot k)→ZMod N→Run (Outcome N (ZMod N))
  | [],z => (.row z,A+1)
  | j::js,z =>
    let field := fieldRun A archive F ids j
    match field.1 with
    | .failed => (.failed,field.2+A+1)
    | .factor d hd => (.factor d hd,field.2+A+1)
    | .row x =>
      let rest := itineraryRun A archive F ids js (z*x)
      (rest.1,field.2+rest.2+unitTicks A N)

theorem itinerary_value (A : ℕ) (pos : 0<N) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) (js : List (FieldSlot k)) (z : ZMod N) :
    (itineraryRun A archive F ids js z).1=LiteralArchiveSquare.multiplyFieldsRows archive F ids js z := by
  induction js generalizing z with
  | nil => rfl
  | cons j js ih =>
    simp only [itineraryRun,LiteralArchiveSquare.multiplyFieldsRows,field_value _ pos]
    cases LiteralArchiveSquare.fieldRows archive F ids j with
    | failed => rfl
    | factor d cert => rfl
    | row x => exact ih (z*x)

def runRows (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) : Run (Outcome N (ZMod N)) :=
  let entries := ids.flatMap (fun r=>NativePhysicalExponents.entries (slotID (archive.origin r)) (archive.record r))
  let rational := rationalRun A F.keyResidue entries
  let visits := archive.privateRows.length+archive.pivotRows.length+1
  let setup := 64*(A+1)*(ids.length+1)*visits+
    64*(A+1)*(entries.length+1)*(keyWidths entries+1)^2
  match rational.1 with
  | .failed => (.failed,rational.2+setup)
  | .factor d hd => (.factor d hd,rational.2+setup)
  | .row a =>
    let fields := itineraryRun A archive F ids (LiteralArchiveSquare.itinerary k) a
    (fields.1,rational.2+fields.2+setup)

theorem runRows_value (A : ℕ) (pos : 0<N) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) :
    (runRows A archive F ids).1=LiteralArchiveSquare.runRows archive F ids := by
  simp only [runRows,LiteralArchiveSquare.runRows,rational_value _ pos]
  cases LiteralPublicRationalEval.run F.keyResidue
      (ids.flatMap (fun r=>NativePhysicalExponents.entries (slotID (archive.origin r)) (archive.record r))) with
  | failed => rfl
  | factor d cert => rfl
  | row a => exact itinerary_value _ pos _ _ _ _ _

end BitPublicBackendClock

set_option linter.hashCommand false in
#print axioms BitPublicBackendClock.runRows_value
