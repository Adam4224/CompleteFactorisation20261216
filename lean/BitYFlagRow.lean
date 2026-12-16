module

public import BitYFlagReduce
public import BitYUniform

@[expose] public section

/-! One fixed row program and exponent are chosen before any input.
Their price uses the entered row's size and the field callback price. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYSparseMount (data vec)
open BitYSparseCode (push)
open BitYProbeCount (packList)
open BitYPublic (RRows RRecords RPair RWord)
open NativePhysicalPrepared (Returned)
open NativeObservedArchive (PivotRows)
open BitSparseResidentLayout (archiveFlags)
open SparseParityRuns (flags)
open RetainedColumnCodes (code)
open LiteralPublicFlags (emit)
variable {N k K B m : ℕ} {F : Family N k} {f x y : T}

open Request (width input)
open BitYSparseMount (unit)

theorem raw_size (r : Request) :
    ∀ p∈raw r,(code r.F.probeCount p.1).size≤16*(width r+3) := by
  have tags : 3≤width r+3 := Nat.le_add_left _ _
  have fit := r.room.trans ((Nat.le_add_left r.B r.K).trans (Nat.le_add_right _ 3))
  have h := (BitFlagScan.room 0 r.F r.j r.rs r.priv _ tags fit).2.2
  rw [BitFlagEmission.emit_value] at h
  exact fun p hp=>BitArchiveKeys.code_width _ tags p.1 (h p hp)

def single (F : Family N k) (j : FieldSlot k) (rs : Records) (priv : Bool) :=
  data (code F.probeCount) (flags (code F.probeCount) (emit F j rs priv))

theorem computed : Fast input width (fun r=>single r.F r.j r.rs r.priv) := by
  obtain ⟨p,_,hp,run⟩ := emitted.fast
  have len : Small width (fun r=>(raw r).length) :=
    emitted.len.mono (by simp)
  have bound := (Small.const 16).mul ((Small.scale (w:=width)).add (.const 3))
  have each := ((Small.const 76).mul bound).add (.const 140)
  have fee := (len.mul ((len.mul each).add (.const 55))).add (.const 6)
  exact ⟨.app (.lam reduceBody) p,_,(((Small.const 1).add hp).add fee).add (.const 1),
    fun r c=>.app .lam (run r c) (reduce_run _ (RetainedColumnCodes.injective _)
      (raw r) (raw_size r) _)⟩

def rowBody := BitYSeed.body computed
def rowCost (K B : ℕ) := (K+B+2)^BitYSeed.exp computed

theorem row_run (r : Request) (c : T) :
    Within rowBody (.pair r.input c) (single r.F r.j r.rs r.priv) (rowCost r.K r.B) :=
  BitYSeed.priced computed r c

def privateBody : T :=
  .app (.lam rowBody) (.mk (.fst .arg) (.mk (.literal .nil) (.mk (.snd (.snd .arg)) (.literal (.bit true)))))

def pivotBody : T :=
  let p := T.snd .arg
  let slot := T.mk (.fst (.snd p)) (.literal .nil)
  let recs := T.mk (.mk (.fst p) (.snd (.snd p))) (.literal .nil)
  .app (.lam rowBody) (.mk (.fst .arg) (.mk slot (.mk recs (.literal .nil))))

theorem private_run (h : Ready F f K) (r : Fin m × Records)
    (rep : RP (RF m) RRecords r x) (room : (BitFlagScan.row F none r.2).bits≤B) (c : T) :
    Within privateBody (.pair (.pair f x) c) (single F none r.2 true) (rowCost K B+50) := by
  obtain ⟨u,v,rfl,_,hv⟩ := rep
  obtain ⟨s⟩ := h none
  let q : Request := ⟨N,k,F,none,r.2,true,f,v,hv,K,s,B,room⟩
  have a : Within .arg (.pair (.pair f (.pair u v)) c) (.pair f (.pair u v)) 2 := .arg
  exact (Within.app .lam (a.left.mk (Within.literal.mk (a.right.right.mk .literal)))
    (row_run q _)).mono (by dsimp [q]; omega)

theorem pivot_run (h : Ready F f K) (r : (ℕ×ℕ)×(Fin k×Word))
    (rep : RP RPair (RP (RF k) RWord) r x)
    (room : (BitFlagScan.row F (some r.2.1) [(r.1,r.2.2)]).bits≤B) (c : T) :
    Within pivotBody (.pair (.pair f x) c)
      (single F (some r.2.1) [(r.1,r.2.2)] false) (rowCost K B+50) := by
  obtain ⟨u,_,rfl,hu,v,z,rfl,rfl,hz⟩ := rep
  obtain ⟨s⟩ := h (some r.2.1)
  let q : Request := ⟨N,k,F,some r.2.1,[(r.1,r.2.2)],false,f,.pair (.pair u z) .nil,
    ⟨_,_,rfl,⟨_,_,rfl,hu,hz⟩,rfl⟩,K,s,B,room⟩
  let arg := T.pair f (.pair u (.pair (num r.2.1.val) z))
  have a : Within .arg (.pair arg c) arg 2 := .arg
  have addr := a.right.right.left.mk (Within.literal (y:=.nil))
  have recs := (a.right.left.mk a.right.right.right).mk (Within.literal (y:=.nil))
  exact (Within.app .lam (a.left.mk (addr.mk (recs.mk .literal))) (row_run q _)).mono
    (by dsimp [q]; omega)

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.pivot_run
