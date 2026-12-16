module

public import BitYReconstructArchiveLists

@[expose] public section

/-! A row identifier retains the private/pivot tag and the finite
binary position on that side. Return origin and records together,
so an access to a pivot pays for one list lookup. -/
noncomputable section
namespace BitYReconstructArchive
open BitXCode BitYCost BitYPre
open BitYPublic (RRows RRecords RPair RWord)
open NativeMixedLedger (Archive FieldSlot slotID slotID_injective)
open BitYFamily (slot)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
variable {raw k W K i j l n m : ℕ} {A : Archive raw k}
variable {x y z t f g u v ρ P Q : T}
variable {α : Type} {R : Rel α} {xs ys : List α}

abbrev RIndex (A : Archive raw k) := RSum (RF A.privateRows.length) (RF A.pivotRows.length)
abbrev RPivots (k : ℕ) := RL (RP RPair (RP (RF k) RWord))
def Valid (A : Archive raw k) (x : T) :=
  RRows raw A.privateRows x.left ∧ RPivots k A.pivotRows x.right.left

def rows (A : Archive raw k) := A.privateRows.length+A.pivotRows.length
def width (A : Archive raw k) := k.size+(rows A).size
def rowFee (A : Archive raw k) := unitCost (width A)*(rows A+1)

theorem valid_pair {u : T} (a : RRows raw A.privateRows x) (b : RPivots k A.pivotRows y) :
    Valid A (.pair x (.pair y u)) := ⟨a,b⟩

theorem fit_left (A : Archive raw k) : A.privateRows.length.size ≤ width A :=
  (Nat.size_le_size (Nat.le_add_right _ A.pivotRows.length)).trans (Nat.le_add_left _ _)
theorem fit_right (A : Archive raw k) : A.pivotRows.length.size ≤ width A :=
  (Nat.size_le_size (Nat.le_add_left _ A.privateRows.length)).trans (Nat.le_add_left _ _)

theorem room (A : Archive raw k) :
    stride (width A)*rows A + 200*width A+800 ≤ rowFee A := by
  have h := Nat.mul_le_mul_right (rows A) (show stride (width A) ≤ unitCost (width A)
    by unfold stride unitCost; omega)
  unfold rowFee
  rw [Nat.mul_succ]
  unfold unitCost at *
  omega

def rowsBody := (addCode.app (lengthCode T.arg.fst)).app (lengthCode T.arg.snd.fst)
def rowsCode (x : T) := rowsBody.lam.app x

theorem rows_run (ha : Valid A x) (v : Within P ρ x i) :
    Within (rowsCode P) ρ (num (rows A)) (i+rowFee A) := by
  let e := T.pair x (.pair rowsBody ρ)
  have a : Within .arg e x 2 := Within.arg
  have l := fit_left A
  have r := fit_right A
  have u := Within.app .lam a.fst (length_loop ha.1 l e)
  have w := Within.app .lam a.snd.fst (length_loop ha.2 r e)
  have b := room A
  rw [rows,Nat.mul_add] at b
  exact (Within.app .lam v (add_apply u w)).mono (by omega)

def pivotBody :=
  (succCode.app T.arg.snd.fst).mk ((T.arg.fst.mk T.arg.snd.snd).mk T.nil.literal)
def rowBody :=
  T.arg.fst.branch ((num 0).literal.mk (getCode T.outer.fst T.arg.snd).snd)
    (pivotBody.lam.app (getCode T.outer.snd.fst T.arg.snd))

theorem row_run {r : A.Row} (ha : Valid A x) (hr : RIndex A r y) :
    ∃ z, Call (.pair rowBody x) y (.pair (num (slotID (A.origin r))) z) (rowFee A) ∧
      RRecords (A.record r) z := by
  have fit := room A
  rw [rows,Nat.mul_add] at fit
  cases r with
  | inl i =>
    obtain ⟨_,rfl,rfl⟩ := hr
    let e := T.pair (T.pair (.bit false) (num i.val)) (.pair rowBody x)
    have u : Within .arg e (.pair (.bit false) (num i.val)) 2 := Within.arg
    have v : Within .outer e x 3 := Within.outer
    obtain ⟨z,h,r⟩ := get_run ha.1 (fit_left A) i v.fst u.right
    obtain ⟨a,b,rfl,_,hb⟩ := r
    exact ⟨b,Call.body ((Within.no u.left (Within.mk Within.literal h.right)).mono (by omega)),hb⟩
  | inr i =>
    obtain ⟨_,rfl,rfl⟩ := hr
    let e := T.pair (T.pair (.bit true) (num i.val)) (.pair rowBody x)
    have u : Within .arg e (.pair (.bit true) (num i.val)) 2 := Within.arg
    have v : Within .outer e x 3 := Within.outer
    obtain ⟨z,h,r⟩ := get_run ha.2 (fit_right A) i v.snd.fst u.right
    let j := (A.pivotRows.get i).2.1
    obtain ⟨a,b,rfl,ha,hb⟩ := r
    obtain ⟨_,t,rfl,rfl,ht⟩ := hb
    have arg := Within.arg (x:=T.pair a (.pair (num j.val) t)) (f:=.pair pivotBody e)
    have s := succ_apply arg.right.left
    have rec' := Within.mk (Within.mk arg.left arg.right.right) (Within.literal (y:=.nil))
    have q := Within.app .lam h (Within.mk s rec')
    have sj : j.val.size ≤ width A :=
      (Nat.size_le_size j.isLt.le).trans (Nat.le_add_right _ _)
    exact ⟨_,Call.body ((Within.yes u.left q).mono (by omega)),_,_,rfl,⟨_,_,rfl,ha,ht⟩,rfl⟩

end BitYReconstructArchive
#print axioms BitYReconstructArchive.row_run
#print axioms BitYReconstructArchive.rows_run
