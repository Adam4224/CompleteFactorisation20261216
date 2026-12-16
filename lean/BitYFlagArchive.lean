module

public import BitYFlagMounted
public import BitYFlagReply

@[expose] public section

/-! Drop-in archive program. No width, degree, budget or solver certificate
is passed as a runtime parameter. The table and the payload are computed
from the same family, pivot and row values supplied by the caller. -/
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

open BitYSparseMount (append_run appendBody lengthBody length_run vec_map)
open BitYSparseCode (tick)
open BitFlagScan (scan peak_spec)
variable {rs : Returned m} {ps : PivotRows k}


open BitYSparseMount (run issue chartBody chartCost)
open BitYSparseCode (paid idx)
open BitYSparseCore (RMount coreBody coreCost core_counted)
open BitSparsePaidMounted (solve)
open BitYPacket (cost solve_counted RAnswer)

open BitXUncut (archive)

def inject : T :=
  .mk (.fst .arg) (.mk (.snd .arg) (.mk (index 2) (index 1)))

def archiveBody : T :=
  let f := index 4
  let privateRows := index 3
  let pivots := index 2
  let arg := T.mk f (.mk privateRows pivots)
  let call := T.app (.lam inject) (.app (.lam tableBody) arg)
  .app (.lam replyBody) (.mk (.mk f pivots) (.fst (.app (.lam run) call)))

def archiveCode : T :=
  .lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam archiveBody)))))))

def elapsed (F : Family N k) (rs : Returned m) (ps : PivotRows k) (j K B : ℕ) :=
  tableCost K B (rs.length+ps.length)+receipt F rs ps j B+200

def inner (f x y : T) (j : ℕ) (bits : List Bool) (ρ : T) :=
  let p := archiveBody
  push (.bits bits) p (push (num j) (.lam p) (push y (.lam (.lam p))
    (push x (.lam (.lam (.lam p))) (push f (.lam (.lam (.lam (.lam p)))) ρ))))

theorem applied (hf : RFamily N k F f) (h : Ready F f K)
    (pr : RRows m rs x) (pv : RPivots k ps y)
    (room : (scan F rs ps).1≤B) (j : ℕ) (bits : List Bool) (ρ : T) :
    ∃ z, Within archiveBody (inner f x y j bits ρ) z (elapsed F rs ps j K B) ∧
      Response N k (archive F rs ps j bits) z := by
  let env := inner f x y j bits ρ
  have a := idx 4 f (env:=env) rfl
  have b := idx 3 x (env:=env) rfl
  have c := idx 2 y (env:=env) rfl
  have tab := Within.app .lam (a.mk (b.mk c)) (table_run h pr pv room env)
  let mat := T.pair (num (rs.length+ps.length)) (table F rs ps)
  let ctx := push mat inject env
  have u : Within .arg ctx mat 2 := .arg
  have packet := Within.app .lam tab (u.left.mk (u.right.mk
    ((idx 2 (num j) (env:=ctx) rfl).mk (idx 1 (.bits bits) (env:=ctx) rfl))))
  obtain ⟨t,e,r⟩ := mounted room j bits env
  have ans := Within.app .lam packet e
  obtain ⟨z,g,hz⟩ := reply_run hf pv r env
  exact ⟨z,(Within.app .lam ((a.mk c).mk ans.left) g).mono (by unfold elapsed; omega),hz⟩

def frame (N m k : ℕ) (ρ : T) :=
  let p := T.lam (.lam (.lam (.lam (.lam archiveBody))))
  push (num k) p (push (num m) (.lam p) (push (num N) (.lam (.lam p)) ρ))

theorem archive_rule (ρ : T) : Realizes ArchiveRel (@archive) archiveCode ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  intro F f hf
  apply Realizes.lam
  intro rs x pr
  apply Realizes.lam
  intro ps y pv
  apply Realizes.lam
  rintro j _ rfl
  apply Realizes.lam
  intro bits b hb
  rw [BitYCoin.input_repr bits b hb]
  obtain ⟨_,h⟩ := ready hf
  obtain ⟨t,v,r⟩ := applied hf h pr pv le_rfl j bits (frame N m k ρ)
  exact ⟨t,v.value,r⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.archive_rule
