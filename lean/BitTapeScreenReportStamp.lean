module

public import BitTapeScreenReportGate
public import BitTapeScreenReportPrivateHeader

@[expose] public section

/-! Prepare the integer cutoff schedule and return the two-tree
private screen stamp, without carrying the full private state. -/
noncomputable section
namespace BitTape.ScreenReport
namespace Stamp
open BitXCode (T num smallTree)
open BitYCost (Call Within)
open BitYPrivate (ScreenCase cutoff_pair_fast neutralBody neutral_counted smallTree_cast)
open TreeIO (width frame state)
open SmallPart (Tree)
open LatePrivateReports (neutral stamp)
open BitScreenArithmeticCutoffs (base_cutoff_eq target_eq)
open BitYFeasible (Small)
set_option maxRecDepth 2400
set_option maxHeartbeats 1200000

def src (s : ScreenCase) :=
  privateInput s.schedule.k s.schedule.N s.schedule.screen s.cofactor
def job (s : ScreenCase) : Job :=
  ⟨s.schedule.N,s.size,s.base,s.target,s.size,s.cofactor⟩
def out (s : ScreenCase) (pos : 0<s.cofactor) (t : Tree s.cofactor) :=
  privateOutput (stamp s.schedule.N s.schedule.screen pos t)

def prepBody : T :=
  let a := T.snd (.snd (.snd .arg))
  let cfg := T.mk (.fst .arg) (.mk (.fst (.snd .arg)) (.fst (.snd (.snd .arg))))
  let schedule := T.app (.lam (BitYSeed.body cutoff_pair_fast)) cfg
  let base := T.fst schedule
  let target := T.fst (.snd schedule)
  let L := T.snd (.snd schedule)
  let args := T.mk (.literal (.bit true)) (.mk (.fst (.snd .arg)) (.mk L (.mk base (.mk target (.mk L a)))))
  .mk args (.literal (.bit true))
def prepCode := T.pair prepBody .nil
def finishBody : T :=
  let a := T.snd (.snd (.snd (.fst .arg)))
  let n := T.app (.lam neutralBody) a
  .mk (.mk n (.mk (.snd .arg) (.literal .nil))) (.literal .nil)
def finishCode := T.pair finishBody .nil

def visits (s : ScreenCase) := 4*(s.width+2)^BitYSeed.exp cutoff_pair_fast+200
def room (s : ScreenCase) := 16*(s.width+5)
def prepWork (s : ScreenCase) := TreeIO.fee prepCode (room s+dataRoom (job s)+visits s)
def finishWork (s : ScreenCase) := TreeIO.fee finishCode
  (room s+treeRoom s.cofactor+1+(room s+treeRoom s.cofactor)+240)
def extra (s : ScreenCase) := keepCost (room s) (prepWork s+1)+1+finishWork s

theorem prep_call (s : ScreenCase) :
    Call prepCode (src s) (.pair (request true (job s)) (.bit true)) (visits s) := by
  apply Call.body
  let e := frame prepBody (src s) .nil
  have a : Within .arg e (src s) 2 := Within.arg
  have cfg := a.left.mk (a.right.left.mk a.right.right.left)
  have c := Within.app Within.lam cfg (BitYSeed.priced cutoff_pair_fast s.schedule _)
  have tail := c.right.left.mk (c.right.right.mk a.right.right.right)
  have arg := (Within.literal (y:=.bit true)).mk (a.right.left.mk (c.right.right.mk (c.left.mk tail)))
  exact (arg.mk Within.literal).mono (by unfold visits ScreenCase.width;omega)

theorem out_eq (s : ScreenCase) (pos : 0<s.cofactor) (t : Tree s.cofactor) :
    out s pos t = .pair (smallTree (neutral s.cofactor pos)) (.pair (smallTree t) .nil) := by
  simp only [out,privateOutput,stamp,smallTree_cast]

theorem finish_call (s : ScreenCase) (pos : 0<s.cofactor) (t : Tree s.cofactor) :
    Call finishCode (.pair (src s) (smallTree t)) (.pair (out s pos t) (.bit false)) 240 := by
  rw [out_eq]
  apply Call.body
  let e := frame finishBody (.pair (src s) (smallTree t)) .nil
  have a : Within .arg e (.pair (src s) (smallTree t)) 2 := Within.arg
  have b := Within.app Within.lam a.left.right.right.right (neutral_counted pos _)
  exact ((b.mk (a.right.mk Within.literal)).mk Within.literal).mono (by decide)

theorem width_src (s : ScreenCase) : width (src s) ≤ room s := by
  have := Genus.width_num s.schedule.k
  have := Genus.width_num s.schedule.N
  have := Genus.width_num s.schedule.screen.val
  have := Genus.width_num s.cofactor
  have := BitYPre.size_self s.schedule.k
  have := BitYPre.size_self s.schedule.screen.val
  have := s.schedule.screen.isLt
  have := Nat.size_le_size s.fit
  simp only [src,privateInput,TreeIO.pair_width,room,ScreenCase.width,BitYPrivate.CutoffArgs.width]
  omega

theorem width_neutral {a : ℕ} (pos : 0<a) : width (smallTree (neutral a pos))≤4*a.size+20 := by
  have := Genus.width_num a
  have tag : width (.tag 1)≤16 := by decide
  unfold neutral
  split
  · rw [smallTree_cast,smallTree,TreeIO.nil_width];omega
  · rw [smallTree,TreeIO.pair_width];omega

theorem width_out (s : ScreenCase) (pos : 0<s.cofactor) (t : Tree s.cofactor) (h : shape t) :
    width (out s pos t) ≤ room s+treeRoom s.cofactor := by
  have := width_neutral pos
  have := Nat.size_le_size s.fit
  have := width_reached h
  simp only [out_eq,TreeIO.pair_width,TreeIO.nil_width,room,ScreenCase.width,BitYPrivate.CutoffArgs.width]
  omega

def block (P : Draw.Block Pair.Port) :=
  (keep ((TreeIO.body prepCode).draw.seq P)).seq (TreeIO.body finishCode).draw

theorem run {P : Draw.Block Pair.Port} (s : ScreenCase) (pos : 0<s.cofactor) {t : Tree s.cofactor}
    {u : List Bool} {k : ℕ} (h : shape t)
    (e : P.Exec (state (request true (job s)) true) (state (smallTree t) false) u k) :
    (block P).Exec (state (src s) true) (state (out s pos t) false) u (extra s+k) := by
  have a := width_src s
  have b := req_width true (job s)
  have c := width_out s pos t h
  have d := width_reached h
  have get := Elliptic.fire (prep_call s)
    (show _ ≤ room s+dataRoom (job s)+visits s by omega)
  have done := Elliptic.fire (finish_call s pos t)
    (show _ ≤ room s+treeRoom s.cofactor+1+(room s+treeRoom s.cofactor)+240
      by rw [TreeIO.pair_width];omega)
  have r := (keep_exec (get.draw.seq e)).seq done.draw
  rw [List.nil_append,List.append_nil] at r
  exact r.mono (by unfold extra prepWork finishWork keepCost;omega)

end Stamp
end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.Stamp.run
