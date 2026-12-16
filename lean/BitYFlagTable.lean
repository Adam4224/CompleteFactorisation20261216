module

public import BitYFlagRow

@[expose] public section

/-! Walk private and pivot streams once each, append the two ordered
blocks, then compute the row count internally. No prebuilt table or
row count appears in the argument. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 700000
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

def table (F : Family N k) (rs : Returned m) (ps : PivotRows k) :=
  vec (data (code F.probeCount)) (archiveFlags F rs ps)

def tableArg (f x y : T) := T.pair f (.pair x y)
def joinBody : T :=
  .app (.lam appendBody)
    (.mk (.app (.lam (mapBody privateBody)) (.mk (.fst .arg) (.fst (.snd .arg))))
         (.app (.lam (mapBody pivotBody)) (.mk (.fst .arg) (.snd (.snd .arg)))))

def joinCost (K B r : ℕ) := r*(rowCost K B+50+32)+r*22+100

theorem joined (h : Ready F f K) (pr : RRows m rs x) (pv : RPivots k ps y)
    (room : (scan F rs ps).1≤B) (ρ : T) :
    Within joinBody (push (tableArg f x y) joinBody ρ) (table F rs ps)
      (joinCost K B (rs.length+ps.length)) := by
  unfold scan at room
  dsimp only at room
  obtain ⟨u,v⟩ := max_le_iff.mp room
  let env := push (tableArg f x y) joinBody ρ
  have a : Within .arg env (.pair f (.pair x y)) 2 := .arg
  let priv := fun z : Fin m × Records=>flags (code F.probeCount) (emit F none z.2 true)
  let piv := fun z : (ℕ×ℕ)×(Fin k×Word)=>flags (code F.probeCount)
    (emit F (some z.2.1) [(z.1,z.2.2)] false)
  let rep := data (code F.probeCount)
  have l := map_run (p:=privateBody) (u:=f) (rep ∘ priv) rs pr (rowCost K B+50)
    (fun r hr _ hx=>private_run h r hx (((peak_spec _ rs).2 r hr).trans u)) env
  have r := map_run (p:=pivotBody) (u:=f) (rep ∘ piv) ps pv (rowCost K B+50)
    (fun z hz _ hy=>pivot_run h z hy (((peak_spec _ ps).2 z hz).trans v)) env
  rw [←vec_pack,←vec_map] at l r
  have start := (Within.app .lam (a.left.mk a.right.left) l).mk
    (Within.app .lam (a.left.mk a.right.right) r)
  apply (Within.app .lam start (append_run rep (rs.map priv) (ps.map piv) env)).mono
  rw [List.length_map,joinCost,Nat.add_mul,Nat.add_mul]
  generalize rowCost K B+50+32 = d
  omega

def measure : T := .mk (.app (.lam lengthBody) .arg) .arg
def tableBody : T := .app (.lam measure) (.app (.lam joinBody) .arg)

def tableCost (K B r : ℕ) := joinCost K B r + r*(tick r+15)+24

theorem table_run (h : Ready F f K) (pr : RRows m rs x) (pv : RPivots k ps y)
    (room : (scan F rs ps).1≤B) (ρ : T) :
    Within tableBody (push (tableArg f x y) tableBody ρ)
      (.pair (num (rs.length+ps.length)) (table F rs ps))
      (tableCost K B (rs.length+ps.length)) := by
  let env := push (tableArg f x y) tableBody ρ
  let ctx := push (table F rs ps) measure env
  have a : Within .arg env (tableArg f x y) 2 := .arg
  have b : Within .arg ctx (table F rs ps) 2 := .arg
  have start := Within.app .lam a (joined h pr pv room env)
  have num := length_run (data (code F.probeCount)) _ (BitYSparse.flags_length F rs ps).le ctx
  rw [BitYSparse.flags_length] at num
  exact (Within.app .lam start ((Within.app .lam b num).mk b)).mono (by unfold tableCost; omega)

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.table_run
