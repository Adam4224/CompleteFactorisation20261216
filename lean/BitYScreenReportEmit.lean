module

public import BitYSourceReport
public import BitYScreenShape
public import BitYPrivateExtractAdapter
public import BitYPreWalkCost

@[expose] public section

/-! The final extraction uses the target supplied by the source
reader. For combined reports the merged tree occupies the second
field of the temporary screen packet. -/
noncomputable section
namespace BitYScreenReport
open BitXCode BitYCost BitYPre
open BitYPrivate hiding RReport
open BitYPublic (RRead)
open BitYSource (RReport read reportInput ReportFee ReportSpec reportScale reportWidth ReportPrice)
open BitYScreen (Cheap cheap_merged)
open SmallPart (Tree extract)
open BitCantorPaidTreeBound (potential)
open BitPrivateReportInput (rational combined emit)
open FifthPrintedGateWiring (Report)
open LatePrivateReports (neutral stamp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
variable {N base target a L W G F : ℕ} {bits : List Bool} {ρ x y z : T} {i j k : ℕ}

def project (tree : T) : T :=
  let found := T.fst (.app (.mk (.literal extractBody) .outer) tree)
  let report := T.mk found (.literal (.pair .nil .nil))
  .branch .arg (.literal .nil) (walkPack report T.arg.fst.snd)

def projectFee (a : ℕ) := (3*a.size+potential a+2)*extractUnit a.size+100

theorem project_some {t : Tree a} {data tree : T}
    (cheap : Cheap t) (bound : nodes t ≤ 3*a.size+potential a+2)
    (sel : Within tree (.pair (.pair (.pair data (.bits bits)) .nil)
      (.pair (project tree) (num target))) (smallTree t) 10) :
    ∃ v, Within (project tree) (.pair (.pair (.pair data (.bits bits)) .nil)
      (.pair (project tree) (num target))) v (projectFee a) ∧
      RRead RReport (some (emit target t,bits)) v := by
  let e := T.pair (T.pair (.pair data (.bits bits)) .nil) (.pair (project tree) (num target))
  have u : Within .arg e (.pair (.pair data (.bits bits)) .nil) 2 := Within.arg
  have l : Within .outer e (num target) 3 := Within.outer
  have v := Within.app (Within.mk (Within.literal (y:=extractBody)) l) sel (extract_counted target t)
  have h := walkPack_counted (Within.mk v.fst (Within.literal (y:=.pair .nil .nil))) u.left.right
  have c := (cheap (y:=target) le_rfl).trans (Nat.mul_le_mul_right _ bound)
  exact ⟨_,(Within.yes u h).mono (by unfold projectFee; omega),
     _,rfl,_,_,rfl,⟨factors_repr _,rfl,trivial⟩,bool_bits bits⟩

def simple := project T.arg.fst.fst
def merged := project T.arg.fst.fst.snd.fst

theorem simple_run (o : Option (Tree a × List Bool))
    (good : ∀ t w, o=some (t,w) → ReachedTree t) (target : ℕ) :
    ∃ v, Within simple (.pair (treeTape o) (.pair simple (num target))) v (projectFee a) ∧
      RRead RReport (o.map fun (t,w) => (emit target t,w)) v := by
  cases o with
  | none => exact ⟨_,(Within.no Within.arg Within.literal).mono (by unfold projectFee; omega),rfl⟩
  | some p =>
    obtain ⟨t,w⟩ := p
    have g := good t w rfl
    have c : Cheap t := fun h => extract_price_le g h
    have := reached_nodes g
    exact project_some (tree:=T.arg.fst.fst) (data:=smallTree t) (target:=target) (bits:=w)
      c (by omega) (Within.arg.left.left.mono (by decide))

theorem merged_run {t : Tree a} (pos : 0<a) (target N : ℕ) (w : List Bool)
    (cheap : Cheap t) (bound : nodes t ≤ 3*a.size+potential a+2) :
    ∃ v, Within merged (.pair (reportTape (some (stamp N 0 pos t,w)))
      (.pair merged (num target))) v (projectFee a) ∧ RRead RReport (some (emit target t,w)) v := by
  rw [stamp_tree]
  exact project_some (tree:=T.arg.fst.fst.snd.fst) (target:=target) (bits:=w)
    (data:=.pair (smallTree (neutral a pos)) (.pair (smallTree t) .nil))
    cheap bound (Within.arg.left.left.right.left.mono (by decide))

end BitYScreenReport
#print axioms BitYScreenReport.merged_run
