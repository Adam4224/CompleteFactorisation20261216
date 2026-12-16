module

public import BitFlagAtom
public import BitFlagLists

@[expose] public section

/-! Astra 6.2. For each actual probe, visit the words of the row once,
including the exponent belonging to each word. A modular-power receipt
is produced only by the branch selected by the numeric modulus. -/
namespace BitFlagProbe
open BitSparsePaidFold BitFlagLists BitFlagAtom
open MainInternalRequestLoop (Atom Word)
open NativeMixedLedger (Family FieldSlot)
open NativePrintedExtras (MatrixKey)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def span (p : ℕ) (a : Atom) := max p.size (max a.point.1.size a.point.2.size)
def atomBill (A p : ℕ) (a : Atom) := powerBill A p.size+wordBill A p.size+wordBill A (span p a)+5

def bit (p : ℕ) (r : ZMod p) (a : Atom) : ZMod 2 :=
  if LiteralPublicFlags.probeBit ((a.point.1:ZMod p)-(a.point.2:ZMod p)*r) then 1 else 0

def atom (A p : ℕ) (r : ZMod p) (a : Atom) : Paid (bit p r a) (atomBill A p a) := by
  let z := (a.point.1:ZMod p)-(a.point.2:ZMod p)*r
  let q := BitFlagAtom.probe A p z p.size le_rfl
  refine ⟨if q.value then 1 else 0,q.work+wordBill A (span p a)+5,?_,?_⟩
  · rw [q.agrees]; rfl
  · exact Nat.add_le_add_right (Nat.add_le_add_right q.fits _) _

def wordBill' (A p : ℕ) (xs : Word) := sumPrice (fun a=>atomBill A p a+6) xs+1

def word (A p : ℕ) (r : ZMod p) (xs : Word) : Paid ((xs.map (bit p r)).sum) (wordBill' A p xs) :=
  match xs with
  | [] => by simpa [wordBill',sumPrice] using charge (0 : ZMod 2) 1
  | a::tl => by
    let head := atom A p r a
    let rest := word A p r tl
    refine ⟨head.value+rest.value,head.work+rest.work+6,?_,?_⟩
    · simpa only [List.map_cons,List.sum_cons] using congrArg₂ (·+·) head.agrees rest.agrees
    · have hh := head.fits; have ht := rest.fits
      simp only [wordBill',sumPrice,List.map_cons,List.sum_cons] at ht ⊢; omega

abbrev Records := PrivateWordProduct.Records
def rowBill (A p : ℕ) (rs : Records) := sumPrice (fun w=>(wordBill' A p w.2+wordBill A w.1.2.size)+7) rs+1

def row (A p : ℕ) (r : ZMod p) (xs : Records) :
    Paid (LiteralPublicFlags.rowColumn xs (fun w=>(w.map (bit p r)).sum)) (rowBill A p xs) :=
  match xs with
  | [] => by simpa [rowBill,sumPrice,LiteralPublicFlags.rowColumn] using charge (0 : ZMod 2) 1
  | w::tl => by
    let head := word A p r w.2
    let rest := row A p r tl
    refine ⟨(w.1.2:ZMod 2)*head.value+rest.value,head.work+wordBill A w.1.2.size+rest.work+7,?_,?_⟩
    · rw [head.agrees,rest.agrees]; simp only [LiteralPublicFlags.rowColumn,List.map_cons,List.sum_cons]
    · have hh := head.fits; have ht := rest.fits
      simp only [rowBill,sumPrice,List.map_cons,List.sum_cons] at ht ⊢; omega

def entry {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) (i : F.Probe j) :=
  let probe := F.probes j i
  let v := row A probe.p probe.r rs
  let tag : MatrixKey F := .certificate (.probe j i)
  ((tag,v.value),v.work+6)

def entries {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) :=
  let load := fun i : F.Probe j =>
    let p := entry A F j rs i
    let q := F.probes j i
    (⟨p.1,p.2,rfl,Nat.add_le_add_right (row A q.p q.r rs).fits 6⟩ :
       Paid p.1 (rowBill A q.p rs+6))
  gather load (List.finRange (F.probeCount j))

theorem entries_eq {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : Records) :
    (entries A F j rs).value=LiteralPublicFlags.probeEntries F j rs := by
  rw [(entries A F j rs).agrees,←List.ofFn_eq_map]
  unfold LiteralPublicFlags.probeEntries
  apply congrArg List.ofFn; funext i
  simp only [entry,(row _ _ _ _).agrees]
  rfl

end BitFlagProbe
set_option linter.hashCommand false in
#print axioms BitFlagProbe.entries_eq
