module

public import BitFlagEntries
public import BitFlagIdeal
public import BitFlagProbe
public import BitFlagSignCost

@[expose] public section

/-! Astra 6.2. Construct every component of the actual public parity row.
The traversal carries the work of each generator and its final list copies. -/
namespace BitFlagEmission
open BitSparsePaidFold BitFlagLists
open NativeMixedLedger (Family FieldSlot slotID)
open NativePrintedExtras (MatrixKey)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
set_option autoImplicit false
set_option maxHeartbeats 1900000

abbrev Run (α : Type) := α×ℕ
def forget {α : Type} {x : α} {n : ℕ} (p : Paid x n) : Run α := (p.value,p.work)

def relabel {α β : Type} (src : Run (List α)) (f : α→β) (fee : α→ℕ) : Run (List β) :=
  let q := gather (fun a=>charge (f a) (fee a)) src.1
  (q.value,src.2+q.work)

theorem relabel_value {α β : Type} (src : Run (List α)) (f : α→β) (fee : α→ℕ) :
    (relabel src f fee).1=src.1.map f := (gather _ _).agrees

def join {α : Type} (parts : List (Run (List α))) : Run (List α) :=
  match parts with
  | [] => ([],1)
  | p::tl =>
    let r := join tl
    let q := BitSparsePaidScan.append p.1 r.1
    (q.value,p.2+r.2+q.work+4)

theorem join_value {α : Type} (ls : List (Run (List α))) : (join ls).1=(ls.map Prod.fst).flatten := by
  induction ls with
  | nil => rfl
  | cons p ls ih => simp only [join,(BitSparsePaidScan.append _ _).agrees,ih,List.map_cons,List.flatten_cons]

theorem join_price {α : Type} (ls : List (Run (List α))) :
    (join ls).2≤sumPrice (fun p=>p.2+3*(p.1.length+1)+4) ls+1 := by
  induction ls with
  | nil => exact le_rfl
  | cons p tl ih =>
    have h := (BitSparsePaidScan.append p.1 (join tl).1).fits
    simp only [join,sumPrice,List.map_cons,List.sum_cons]
    simp only [sumPrice] at ih; omega

def oldIdeal (bad : ℤ) (w : (ℕ×ℕ)×Word) :=
  (LiteralPublicFlags.idealEntries bad w.2).map fun z=>(z.1,(w.1.2:ZMod 2)*z.2)

def ideal (A : ℕ) (bad : ℤ) (rs : Records) :=
  flatten (fun w=>let q := BitFlagIdeal.weighted A bad w
    (⟨q.1,q.2,BitFlagIdeal.weighted_value A bad w,le_rfl⟩ : Paid (oldIdeal bad w) q.2)) rs

def emit {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) (privateRow : Bool) :
    Run (List (MatrixKey F×ZMod 2)) :=
  let rat := relabel (forget (BitFlagEntries.rational A (slotID j) rs))
    (fun z=>((.certificate (.rational z.1),z.2):MatrixKey F×ZMod 2))
    (fun z=>BitFlagAtom.wordBill A z.2.natAbs.size)
  let ideals := relabel (forget (ideal A (F.bad j) rs)) (fun z=>((.certificate (.ideal j z.1),z.2):MatrixKey F×ZMod 2)) (fun _=>6)
  let probes := forget (BitFlagProbe.entries A F j rs)
  let norms := relabel (forget (BitFlagEntries.norm A rs)) (fun z=>((.normPrime z.1,z.2):MatrixKey F×ZMod 2))
    (fun z=>BitFlagAtom.wordBill A z.2.size)
  let occ := BitFlagSummary.occurrences A rs
  let sign := BitFlagSignCost.sign (F.proposal j).form A occ.value rs
  let tail : List (MatrixKey F×ZMod 2) := [(.occurrence j,occ.value),(.normSign,sign.1),(.privateParity,if privateRow then 1 else 0)]
  join [rat,ideals,probes,norms,(tail,occ.work+sign.2+BitFlagAtom.wordBill A (max occ.value.size sign.1.size)+10)]

theorem emit_value {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) (privateRow : Bool) :
    (emit A F j rs privateRow).1=LiteralPublicFlags.emit F j rs privateRow := by
  simp only [emit,join_value,List.map_cons,List.map_nil,List.flatten,List.append_nil,relabel_value,forget,
    BitFlagEntries.rational_value,(ideal A (F.bad j) rs).agrees,BitFlagProbe.entries_eq,BitFlagEntries.norm_value,
    (BitFlagSummary.occurrences A rs).agrees,BitFlagSignCost.value,LiteralPublicFlags.emit,List.append_assoc]
  rfl

end BitFlagEmission
set_option linter.hashCommand false in
#print axioms BitFlagEmission.emit_value
