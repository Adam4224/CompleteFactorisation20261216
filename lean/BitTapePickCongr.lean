module

public import BitTapePickPayload

@[expose] public section

/-! The delimited content stream determines the rational entries,
report counts and all field point coordinates used by the backend. -/
namespace BitTape.Pick.Content
open NativeMixedLedger (Archive FieldSlot slotID)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open BitFlagScan (Meter read pair atom record walk join)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 22000
variable {X Y : Type} {raw k N : ℕ}

open ScaleRun (maskRow)
open NativePhysicalExponents (entries)
open LiteralPhysicalFieldData (copies)
open BitPublicBackendClock

theorem frame {u v : List Bool} {xs ys : L} (e : maskRow u ++ xs = maskRow v ++ ys) :
    u=v ∧ xs=ys := by
  induction u generalizing v with
  | nil => cases v <;> simp [maskRow,bits] at e ⊢; exact e
  | cons a u ih =>
    cases v with
    | nil => simp [maskRow,bits] at e
    | cons b v =>
      change Cell.bit a :: (maskRow u ++ xs) = Cell.bit b :: (maskRow v ++ ys) at e
      obtain ⟨eq,tail⟩ := List.cons.inj e
      cases eq
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

variable {raw' : ℕ} {A : Archive raw k} {B : Archive raw' k}

theorem readback {xs : List A.Row} {ys : List B.Row}
    (eq : bodies (body A) xs = bodies (body B) ys) :
    xs.map (view A) = ys.map (view B) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bodies,maskRow] at eq ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [bodies,maskRow] at eq
    | cons y ys =>
      rw [bodies,bodies,List.flatMap_cons,List.flatMap_cons] at eq
      obtain ⟨head,tail⟩ := frame eq
      exact congrArg₂ List.cons (bundle.inj head) (ih tail)

def reduce (a : Atom) : Atom := {a with parent:=0}
def erase (rs : Records) : Records :=
  rs.map fun x=>((0,x.1.2), x.2.map reduce)

theorem reduce_eq (rs : Records) :
    erase rs = (rs.map summary).map
      (fun x=>((0,x.1), x.2.map (fun a=>⟨0,a.1,a.2.2,a.2.1⟩))) := by
  simp only [erase,summary,List.map_map,Function.comp_def,coordinates]
  rfl

theorem entries_eq (field : ℕ) (rs : Records) :
    entries field (erase rs) = entries field rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    change entries field (((0,x.1.2),x.2.map reduce)::erase xs) = _
    simp only [entries,ih,List.map_map,Function.comp_def,reduce,FifthSignedSourceWord.correction]

theorem copies_eq (rs : Records) : copies (erase rs) = (copies rs).map reduce := by
  simp only [copies,erase,List.map_flatten,List.map_map,Function.comp_def,List.map_replicate]

theorem atoms_eq (clock : ℕ) (a : ℤ) (xs : List Atom) :
    atomsRun clock a (xs.map reduce) = atomsRun clock a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,atomsRun,ih,LiteralPhysicalFieldData.atomWord,reduce]

theorem products_eq {n : ℕ} (clock : ℕ) (P : NativeInitializedField.Proposal N n)
    (low : List ℤ) (rs : Records) :
    productsOn clock P low (erase rs) = productsOn clock P low rs := by
  simp only [productsOn,copies_eq,atoms_eq,List.map_map,Function.comp_def,List.length_map,
    show (erase rs).length=rs.length by simp [erase]]

end BitTape.Pick.Content
#print axioms BitTape.Pick.Content.products_eq
