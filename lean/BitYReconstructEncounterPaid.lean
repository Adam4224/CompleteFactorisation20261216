module

public import BitYReconstructEncounterWord
import all BitFlagScanVolume

@[expose] public section

/-! Construct the ordered encounter stream of runRows. Each identifier
pays for one row lookup, followed by a bounded local traversal. -/
noncomputable section
namespace BitYReconstructEncounter
open BitXCode BitYCost BitYPre
open BitYPublic (RRows RRecords RPair RWord)
open NativeMixedLedger (Archive FieldSlot slotID slotID_injective)
open BitYReconstructArchive
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitYPublic (RAtom)
open FifthSignedSourceWord (RationalKey correction)
open NativePhysicalExponents (entries)
open LiteralPublicRational (Entry code)
open BitYArithmetic (size_mul size_add)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
variable {raw k W K i j l n m : ℕ} {A : Archive raw k}
variable {x y z t f g u v ρ P Q : T}
variable {α : Type} {R : Rel α} {xs ys : List α}
open BitYReconstruct (listTree)
open BitYReconstruct (entryTree keyTree)
variable {d : ℕ} {a : Atom} {pe : ℕ×ℕ}
open private words from BitFlagScanVolume
open BitYFeasible (Small)
variable {ids : List A.Row}

def rowEntries (A : Archive raw k) (r : A.Row) :=
  entries (slotID (A.origin r)) (A.record r)
def emitBody := recordsBody.lam.app ((rowBody.literal.mk T.outer).app T.arg)
def encounters (archive ids : T) := gather (emitBody.literal.mk archive) ids

def rowPrice (A : Archive raw k) (W : ℕ) := rowFee A+recordsPrice W+20
def price (W : ℕ) := unitCost W+recordsPrice W+30*(W*(W*(W+2)))+120

theorem emit_run {r : A.Row} (ha : Valid A x) (hr : RIndex A r t)
    (hw : width A ≤ W) (hv : BitYSparse.volume (A.record r) ≤ W) :
    Call (.pair emitBody x) t (listTree entryTree (rowEntries A r)) (rowPrice A W) := by
  obtain ⟨z,h,hz⟩ := row_run ha hr
  have lim := (slot_width (A.origin r)).trans ((Nat.le_add_right _ _).trans hw)
  let e := T.pair t (.pair emitBody x)
  have arg : Within T.arg e t 2 := Within.arg
  have lookup := h.run (Within.mk Within.literal Within.outer) arg
  have pay := (records_run lim hv hz e).run Within.lam lookup
  exact Call.body (pay.mono (by unfold rowPrice; omega))

theorem total (A : Archive raw k) (n W : ℕ) (hw : width A ≤ W) :
    blockPrice (rowPrice A W) (W*(W*(W+2))) n+10 ≤ price W*(n+1)*(rows A+1) := by
  have h : unitCost (width A) ≤ unitCost W := by unfold unitCost; omega
  have u := Nat.mul_le_mul_right (rows A) (h.trans (show unitCost W ≤ price W by
    unfold price; omega))
  have z : rowPrice A W+30*(W*(W*(W+2)))+60 ≤ price W*(rows A+1) := by
    unfold rowPrice rowFee
    rw [Nat.mul_succ (unitCost (width A)),Nat.mul_succ (price W)]
    unfold price at *
    omega
  have p : 20 ≤ price W*(rows A+1) := by rw [Nat.mul_succ]; unfold price; omega
  have q := Nat.mul_le_mul_right n z
  unfold blockPrice
  rw [Nat.mul_right_comm (price W),Nat.mul_succ (price W*(rows A+1))]
  omega

theorem run {ARCHIVE IDS : T}
    (ha : Valid A x) (hi : RL (RIndex A) ids t) (hw : width A ≤ W)
    (hv : ∀ r, BitYSparse.volume (A.record r) ≤ W)
    (u : Within ARCHIVE ρ x i) (v : Within IDS ρ t j) :
    Within (encounters ARCHIVE IDS) ρ
      (listTree entryTree (ids.flatMap fun r => entries (slotID (A.origin r)) (A.record r)))
      (i+j+price W*(ids.length+1)*(rows A+1)) := by
  have len (r : A.Row) (_ : r∈ids) : (rowEntries A r).length ≤ W*(W*(W+2)) :=
    BitFlagRowData.rational_length _ _ _ _ ((BitFlagScan.length_le _ _).trans (hv r)) (words (hv r)).1
  have q := gather_run hi len (fun r _ _ hr=>emit_run ha hr hw (hv r)) (Within.mk .literal u) v
  have h := total A ids.length W hw
  exact q.mono (by omega)

theorem price_small : Small id price := by
  unfold price unitCost recordsPrice wordPrice atomPrice primePrice blockPrice arith
  have w : Small id (fun n : ℕ=>n) := Small.scale
  repeat' first | exact w | apply Small.const | apply Small.add | apply Small.mul

end BitYReconstructEncounter
#print axioms BitYReconstructEncounter.run
#print axioms BitYReconstructEncounter.price_small
