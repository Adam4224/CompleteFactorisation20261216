module

public import BitTapePickCongr

@[expose] public section

/-! The selected words and the archive size determine both projections
of runRows. Equality here includes the operation debit as well as the
factor or residue returned, even when one of the guards stops early. -/
namespace BitTape.Pick.Content
open NativeMixedLedger (Archive FieldSlot slotID)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open BitFlagScan (Meter read pair atom record walk join)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 22000
variable {X Y : Type} {raw k N : ℕ}

open NativePhysicalExponents (entries)
open NativeMixedLedger (Family slotID_injective)
open BitPublicBackendClock
variable {raw' : ℕ} {A : Archive raw k} {B : Archive raw' k}
variable {xs : List A.Row} {ys : List B.Row}

def signed (A : Archive raw k) (x : A.Row) :=
  entries (slotID (A.origin x)) (A.record x)

theorem equivalent (h : xs.map (view A) = ys.map (view B)) :
    xs.flatMap (signed A) = ys.flatMap (signed B) ∧
    ∀ j, erase (xs.flatMap (A.fieldRecord j))=erase (ys.flatMap (B.fieldRecord j)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨e,t⟩ := List.cons.inj h
      have eq : A.origin x=B.origin y :=
        slotID_injective (congrArg Prod.fst e)
      have same : erase (A.record x)=erase (B.record y) := by
        rw [reduce_eq,reduce_eq,show (A.record x).map summary=(B.record y).map summary
          from congrArg Prod.snd e]
      obtain ⟨rat,field⟩ := ih t
      constructor
      · rw [List.flatMap_cons,List.flatMap_cons,rat]
        congr 1
        rw [signed,signed,←entries_eq _ (A.record x),same,entries_eq,eq]
      · intro j
        rw [List.flatMap_cons,List.flatMap_cons]
        have add (rs ts : Records) : erase (rs++ts) = erase rs ++ erase ts := List.map_append
        rw [add,add,field,Archive.fieldRecord,Archive.fieldRecord,eq]
        by_cases b : B.origin y=j
        · rw [ite_eq_left b,ite_eq_left b,same]
        · rw [ite_eq_right b,ite_eq_right b]

variable (clock : ℕ) (F : Family N k)
variable (size : count A=count B) (h : xs.map (view A)=ys.map (view B))
include size h

theorem field (j : FieldSlot k) : fieldRun clock A F xs j=fieldRun clock B F ys j := by
  have e := (equivalent h).2 j
  have l : (xs.flatMap (A.fieldRecord j)).length=(ys.flatMap (B.fieldRecord j)).length := by
    simpa only [erase,List.length_map] using congrArg List.length e
  have p : xs.length=ys.length := by simpa only [List.length_map] using congrArg List.length h
  unfold count at size
  have u (q) := (products_eq clock (F.proposal j) q (xs.flatMap (A.fieldRecord j))).symm.trans
    ((congrArg (productsOn clock (F.proposal j) q) e).trans (products_eq _ _ _ _))
  simp only [fieldRun,u,l,p,size]

theorem itinerary (js : List (FieldSlot k)) (z : ZMod N) :
    itineraryRun clock A F xs js z=itineraryRun clock B F ys js z := by
  induction js generalizing z with
  | nil => rfl
  | cons j js ih =>
    rw [itineraryRun,itineraryRun,field clock F size h j]
    cases (fieldRun clock B F ys j).1 <;> first | rfl | simp only [ih]

omit h in
theorem sufficient (eq : bodies (body A) xs=bodies (body B) ys) :
    runRows clock A F xs=runRows clock B F ys := by
  have v := readback eq
  have l : xs.length=ys.length := by simpa only [List.length_map] using congrArg List.length v
  have ep := (equivalent v).1
  have done := itinerary clock F size v
  unfold count at size
  unfold signed at ep
  simp only [runRows,ep,l,size,done]

end BitTape.Pick.Content
#print axioms BitTape.Pick.Content.sufficient
