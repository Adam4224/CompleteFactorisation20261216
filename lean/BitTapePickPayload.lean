module

public import BitTapePickContent

@[expose] public section

/-! Concrete row words include all fields read by numerical reconstruction.
The record label and the atom parent are omitted. -/
namespace BitTape.Pick.Content
open NativeMixedLedger (Archive FieldSlot slotID)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open BitFlagScan (Meter read pair atom record walk join)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
variable {X Y : Type} {raw k N : ℕ}

abbrev Pair := ℕ × ℕ
abbrev PointFactors := Pair × List Pair × List Pair
abbrev Entry := ℕ × List PointFactors
abbrev Payload := ℕ × List Entry

def coordinates (a : Atom) : PointFactors := (a.point,a.algebraic,a.rational)
def summary (r : BitFlagEntries.RowWord) : Entry := (r.1.2,r.2.map coordinates)
def view (A : Archive raw k) (r : A.Row) : Payload := (slotID (A.origin r),(A.record r).map summary)

def coords := together nat nat
def factors := many coords
def atoms := together coords (together factors factors)
def line := together nat (many atoms)
def bundle := together nat (many line)
def body (A : Archive raw k) (r : A.Row) := bundle.put (view A r)

theorem body_eq (A : Archive raw k) (r t : A.Row) : body A r=body A t ↔ view A r=view A t :=
  bundle.inj.eq_iff

theorem pair_bound (p : Pair) : Fits coords p (pair p) :=
  together_bound (nat_bound p.1) (nat_bound p.2)

theorem factors_bound (ps : List Pair) : Fits factors ps (walk pair ps) :=
  many_bound pair_bound ps

theorem atom_bound (a : Atom) : Fits atoms (coordinates a) (atom a) :=
  together_bound (pair_bound a.point) (together_bound (factors_bound a.algebraic) (factors_bound a.rational))

theorem line_bound (r : BitFlagEntries.RowWord) : Fits line (summary r) (BitFlagScan.record r) :=
  together_bound (nat_bound r.1.2) (map_bound coordinates atom_bound r.2)

theorem body_bound (A : Archive raw k) (r : A.Row) :
    (body A r).length ≤ 2*(k.size+1+BitYSparse.volume (A.record r)+1) := by
  have h := together_bound (nat_bound (slotID (A.origin r))) (map_bound summary line_bound (A.record r))
  have le : (slotID (A.origin r)).size≤k.size := by
    apply Nat.size_le_size
    cases A.origin r with
    | none => exact Nat.zero_le k
    | some i => exact i.isLt
  apply h.trans
  change 2*((slotID (A.origin r)).size+1+BitYSparse.volume (A.record r)+1)≤_
  omega

end BitTape.Pick.Content
#print axioms BitTape.Pick.Content.body_bound
