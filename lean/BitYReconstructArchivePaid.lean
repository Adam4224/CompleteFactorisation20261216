module

public import BitYReconstructArchiveRow

@[expose] public section

/-! Ordered field selection scans the supplied identifiers in order.
The recursive call occurs once. Append copies the matching record
spine only, and the copies sum to the exact flattened length. -/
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
variable {field : FieldSlot k} {r : A.Row} {ids : List A.Row}

def slotCode := T.arg.branch (num 0).literal (succCode.app T.arg.fst)
def choose (key row : T) := ((T.literal
  (((eqCode.app T.arg.fst).app T.outer).branch T.nil.literal T.arg.snd)).mk key).app row
def readRow := ((T.literal rowBody).mk T.outer.snd).app T.arg.fst
def walk := T.arg.branch T.nil.literal (appendCode (choose T.outer.fst readRow)
  (T.self.app T.arg.snd))
def fieldReports (field archive ids : T) :=
  ((T.literal walk).mk ((slotCode.lam.app field).mk archive)).app ids

def fieldFee (A : Archive raw k) (field : FieldSlot k) (ids : List A.Row) :=
  2*rowFee A*(ids.length+1)+50*((ids.flatMap (A.fieldRecord field)).length+1)

theorem slot_run (u : Within P ρ (slot field) i) :
    Within (slotCode.lam.app P) ρ (num (slotID field)) (i+15*k.size+30) := by
  cases field with
  | none => exact (Within.app .lam u (Within.no Within.arg .literal)).mono (by omega)
  | some f =>
    have arg := Within.arg (x:=T.pair (num f.val) .nil) (f:=.pair slotCode ρ)
    have := Nat.size_le_size f.isLt.le
    exact (Within.app .lam u (Within.yes arg (succ_apply arg.left))).mono (by omega)

theorem slot_width (field : FieldSlot k) : (slotID field).size ≤ k.size := by
  apply Nat.size_le_size
  cases field with
  | none => exact Nat.zero_le _
  | some f => exact f.isLt

theorem choose_run (u : Within P ρ (num (slotID field)) i)
    (v : Within Q ρ (.pair (num (slotID (A.origin r))) x) j) (h : RRecords (A.record r) x) :
    ∃ y, Within (choose P Q) ρ y (i+j+76*k.size+160) ∧ RRecords (A.fieldRecord field r) y := by
  let test := ((eqCode.app T.arg.fst).app T.outer).branch T.nil.literal T.arg.snd
  have a := Within.arg (x:=T.pair (num (slotID (A.origin r))) x) (f:=.pair test (num (slotID field)))
  have b := Within.outer (x:=T.pair (num (slotID (A.origin r))) x) (f:=test) (ρ:=num (slotID field))
  have q := eq_apply a.left b
  have l := (min_le_right (slotID (A.origin r)).size (slotID field).size).trans (slot_width field)
  unfold Archive.fieldRecord
  by_cases hit : A.origin r = field
  · rw [ite_eq_left hit]
    rw [decide_eq_true (congrArg slotID hit)] at q
    exact ⟨x,(Within.app (Within.mk .literal u) v (Within.yes q a.right)).mono (by omega),h⟩
  · rw [ite_eq_right hit]
    rw [decide_eq_false (show slotID (A.origin r) ≠ slotID field from fun z => hit (slotID_injective z))] at q
    exact ⟨.nil,(Within.app (Within.mk .literal u) v (Within.no q .literal)).mono (by omega),rfl⟩

def walkFee (A : Archive raw k) (field : FieldSlot k) (ids : List A.Row) :=
  2*rowFee A*ids.length + 30*(ids.flatMap (A.fieldRecord field)).length+20

theorem loop (ha : Valid A x) (hi : RL (RIndex A) ids t) (field : FieldSlot k) :
    ∃ z, Within walk (.pair t (.pair walk (.pair (num (slotID field)) x))) z (walkFee A field ids) ∧
      RRecords (ids.flatMap (A.fieldRecord field)) z := by
  induction ids generalizing t with
  | nil =>
    change t=.nil at hi
    subst t
    exact ⟨.nil,(Within.no Within.arg .literal).mono (by unfold walkFee; omega),rfl⟩
  | cons r ids ih =>
    obtain ⟨r',t',rfl,hr,ht⟩ := hi
    obtain ⟨y,cy,hy⟩ := ih ht
    obtain ⟨z,c,h⟩ := row_run ha hr
    let ctx := T.pair (num (slotID field)) x
    let e := T.pair (T.pair r' t') (.pair walk ctx)
    have u : Within T.arg e (.pair r' t') 2 := Within.arg
    have v : Within T.outer e (.pair (num (slotID field)) x) 3 := Within.outer
    have cached := c.run (Within.mk Within.literal v.right) u.left
    obtain ⟨l,a,rl⟩ := choose_run v.left cached h
    have rec' := Within.app Within.self u.right cy
    obtain ⟨out,b,ok⟩ := append_run rl hy a rec'
    have skip : 76*k.size+400 ≤ rowFee A := by have s := room A; unfold width at s; omega
    refine ⟨out,(Within.yes u b).mono ?_,ok⟩
    unfold walkFee
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ (2*rowFee A)]
    omega

theorem reports {FIELD ARCHIVE IDS : T}
    (ha : Valid A x) (hi : RL (RIndex A) ids t)
    (u : Within FIELD ρ (slot field) i) (v : Within ARCHIVE ρ x l) (w : Within IDS ρ t n) :
    ∃ z, Within (fieldReports FIELD ARCHIVE IDS) ρ z (i+l+n+fieldFee A field ids) ∧
      RRecords (ids.flatMap (A.fieldRecord field)) z := by
  obtain ⟨z,h,r⟩ := loop ha hi field
  have ctx := Within.mk (slot_run u) v
  have b : 15*k.size+200 ≤ rowFee A := by have s := room A; unfold width at s; omega
  exact ⟨z,(Within.app (Within.mk .literal ctx) w h).mono (by
    unfold fieldFee walkFee; rw [Nat.mul_succ (2*rowFee A)]; omega),r⟩

end BitYReconstructArchive
#print axioms BitYReconstructArchive.reports
