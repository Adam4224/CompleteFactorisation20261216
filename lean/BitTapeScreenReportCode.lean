module

public import BitTapeScreenReportWidth
public import BitTapeScreenReportKeep

@[expose] public section

/-! A genus-first gate and a second walk on its extracted residual.
All schedules and coefficients are ordinary binary input fields. -/
noncomputable section
namespace BitTape.ScreenReport
open BitXCode (T num smallTree)
open BitYCost (Call Within)
open BitYPrivate (reportPair extractBody extract_counted mergeBody merge_counted packUnit)
open TreeIO (width state frame)
open SmallPart (Tree)
open FastEllipticMergedReport (mergeTree residualDvd residualPositive)
open FastEllipticMergedReport (positive)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

structure Job where
  cap : ℕ
  B : ℕ
  base : ℕ
  target : ℕ
  L : ℕ
  a : ℕ

def request (q : Bool) (x : Job) :=
  T.pair (.bit q) (.pair (num x.cap) (.pair (num x.B) (.pair (num x.base)
    (.pair (num x.target) (.pair (num x.L) (num x.a))))))

def gArg (y L cap a : ℕ) := T.pair (.pair (num y) (num L)) (.pair (num cap) (num a))
def middle (q : Bool) (x : Job) (t : Tree x.a) := T.pair (request q x) (smallTree t)
def residual (x : Job) (t : Tree x.a) := (SmallPart.extract x.base t).2

theorem residual_le (x : Job) (t : Tree x.a) : residual x t ≤ x.a :=
  Nat.le_of_dvd (positive t) (residualDvd x.base t)

def genBody : T :=
  let c := T.snd .arg
  let b := T.snd (.snd c)
  let r := T.snd (.snd b)
  .mk (.mk (.mk (.fst b) (.fst r)) (.mk (.fst c) (.snd r))) (.literal (.bit true))
def genCode := T.pair genBody .nil

theorem gen_call (q : Bool) (x : Job) :
    Call genCode (request q x) (.pair (gArg x.base x.L x.cap x.a) (.bit true)) 64 := by
  apply Call.body
  have src : Within .arg (frame genBody (request q x) .nil) (request q x) 2 := Within.arg
  have b := src.right.right.right
  have r := b.right.right
  exact (((b.left.mk r.left).mk (src.right.left.mk r.right)).mk Within.literal).mono (by decide)

def routeBody : T :=
  .branch (.fst (.fst .arg)) (.mk (.snd .arg) (.literal .nil)) (.mk .arg (.literal (.bit true)))
def routeCode := T.pair routeBody .nil
def routed (q : Bool) (x : Job) (t : Tree x.a) :=
  if q then middle true x t else smallTree t

theorem route_call (q : Bool) (x : Job) (t : Tree x.a) :
    Call routeCode (middle q x t) (.pair (routed q x t) (.bit q)) 20 := by
  apply Call.body
  have arg : Within .arg (frame routeBody (middle q x t) .nil) (middle q x t) 2 := Within.arg
  cases q
  · exact (arg.left.left.no (arg.right.mk Within.literal)).mono (by decide)
  · exact (arg.left.left.yes (arg.mk Within.literal)).mono (by decide)

def extract (p : T) : T :=
  let cut := T.fst (.snd (.snd (.snd (.fst p))))
  .app (.mk (.literal extractBody) cut) (.snd p)

theorem local_extract {x : Job} (t : Tree x.a) (ok : shape t) {ρ p : T} {k : ℕ}
    (src : Within p ρ (middle true x t) k) :
    Within (extract p) ρ (reportPair x.base t) (reads x.a+2*k+12) := by
  have cut := src.left.right.right.right.left
  exact (Within.app ((Within.literal (y:=extractBody)).mk cut) src.right
    (extract_counted x.base t)).mono (by have := price_extract ok x.base;omega)

def fastBody : T :=
  let c := T.snd (.fst .arg)
  let z := T.snd c
  let w := T.snd (.snd z)
  let params := T.mk (.fst z) (.mk (.fst w) (.fst (.snd w)))
  let task := T.mk (.fst c) (.snd (extract .arg))
  .mk (.mk params task) (.literal (.bit true))
def fastCode := T.pair fastBody .nil

theorem fast_call (x : Job) (t : Tree x.a) (ok : shape t) :
    Call fastCode (middle true x t)
      (.pair (Elliptic.input x.B x.target x.L x.cap (residual x t)) (.bit true)) (reads x.a+100) := by
  apply Call.body
  have a : Within .arg (frame fastBody (middle true x t) .nil) (middle true x t) 2 := Within.arg
  have z := a.left.right.right
  have w := z.right.right
  have params := z.left.mk (w.left.mk w.right.left)
  have work := a.left.right.left.mk (local_extract t ok a).right
  exact ((params.mk work).mk Within.literal).mono (by omega)

def joinBody : T :=
  let pair := T.mk (extract (.fst .arg)) (.snd .arg)
  .mk (.app (.lam mergeBody) pair) (.literal .nil)
def joinCode := T.pair joinBody .nil
def joinCost (a : ℕ) := reads a+(a.size+1)*packUnit a.size+520

theorem join_call (x : Job) (t : Tree x.a) (ok : shape t) (u : Tree (residual x t)) :
    Call joinCode (.pair (middle true x t) (smallTree u))
      (.pair (smallTree (mergeTree x.base t u)) (.bit false)) (joinCost x.a) := by
  apply Call.body
  let ρ := frame joinBody (.pair (middle true x t) (smallTree u)) .nil
  have a : Within .arg ρ (.pair (middle true x t) (smallTree u)) 2 := Within.arg
  have arg := (local_extract t ok a.left).mk a.right
  have run := Within.app Within.lam arg (merge_counted (base:=x.base) t u (.pair mergeBody ρ))
  exact (run.mk Within.literal).mono (by unfold joinCost;omega)

end BitTape.ScreenReport
#print axioms BitTape.ScreenReport.join_call

/-! Gate plumbing on two fixed local walk blocks. Genus receives
the original cofactor. Elliptic receives precisely the residual. -/
namespace BitTape.ScreenReport
open BitXCode (T num smallTree)
open BitYCost (Call Within)
open BitYPrivate
open TreeIO (width state frame)
open SmallPart (Tree)
open FastEllipticMergedReport (mergeTree residualPositive)
open NativeLiteralPrimeTest (test)
open LateInternalGatePrices (genus elliptic)
open BitCantorBudgetedTrial (execute exact_trial)
open BitTape.Pair (Port)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def size (x : Job) := x.cap.size+x.B+x.base.size+x.target.size+x.L+x.a.size
def scale (q : Bool) (x : Job) := genus x.base+(if q then elliptic x.target else 0)+1
def gFee (d : ℕ) (x : Job) := (size x+2)^d * (genus x.base+1)
def fFee (d : ℕ) (x : Job) := (size x+2)^d * (elliptic x.target+1)

def GenusLaw (P : Draw.Block Port) (d : ℕ) :=
  ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : Job)
    (_ : 0<x.L) (pos : 0<x.a) (_ : x.a≤x.cap)
    {w t : List Bool} {a : Tree x.a},
    SmallFactorStreamedWalk.execute rh grh x.base x.L x.cap x.a pos w=some (a,t) →
    ∃ u, w=u++t ∧ P.Exec (state (gArg x.base x.L x.cap x.a) true)
      (state (smallTree a) false) u (gFee d x)

def FastLaw (P : Draw.Block Port) (d : ℕ) :=
  ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (x : Job)
    (_ : 0<x.L) (a : ℕ) (pos : 0<a) (_ : a≤x.cap)
    {w t : List Bool} {z : Tree a},
    BitScreenArithmeticGate.walkInput rh grh test x.B x.target x.L x.cap a pos w=some (z,t) →
    ∃ u, w=u++t ∧ P.Exec (state (Elliptic.input x.B x.target x.L x.cap a) true)
      (state (smallTree z) false) u (fFee d x)

def first (G : Draw.Block Port) := keep ((TreeIO.body genCode).draw.seq G)
def genusRun (G : Draw.Block Port) := (first G).seq (TreeIO.body routeCode).draw
def second (F : Draw.Block Port) := keep ((TreeIO.body fastCode).draw.seq F)
def fastRun (F : Draw.Block Port) := (second F).seq (TreeIO.body joinCode).draw
def gateWith (G F : Draw.Block Port) := (genusRun G).seq (optional (fastRun F))

def dataRoom (x : Job) := 80*(size x+1)
def middleRoom (x : Job) := dataRoom x+treeRoom x.a+1
def genWork (x : Job) := TreeIO.fee genCode (2*dataRoom x+64)
def routeWork (x : Job) := TreeIO.fee routeCode (2*middleRoom x+20)
def fastWork (x : Job) := TreeIO.fee fastCode (middleRoom x+dataRoom x+(reads x.a+100))
def joinWork (x : Job) := TreeIO.fee joinCode (middleRoom x+treeRoom x.a+1+treeRoom x.a+joinCost x.a)
def gExtra (x : Job) := keepCost (dataRoom x) (genWork x+1)+1+routeWork x
def fExtra (x : Job) := keepCost (middleRoom x) (fastWork x+1)+1+joinWork x

theorem req_width (q : Bool) (x : Job) : width (request q x) ≤ dataRoom x := by
  have b : width (.bit q)≤3 := by cases q <;> decide
  have := Genus.width_num x.cap
  have := Genus.width_num x.B
  have := Genus.width_num x.base
  have := Genus.width_num x.target
  have := Genus.width_num x.L
  have := Genus.width_num x.a
  have := BitYPre.size_self x.L
  have := BitYPre.size_self x.B
  simp only [request,TreeIO.pair_width,dataRoom,size]
  omega

theorem gArg_width (x : Job) : width (gArg x.base x.L x.cap x.a)≤dataRoom x := by
  have := Genus.width_num x.cap
  have := Genus.width_num x.base
  have := Genus.width_num x.L
  have := Genus.width_num x.a
  have := BitYPre.size_self x.L
  simp only [gArg,TreeIO.pair_width,dataRoom,size]
  omega

theorem fArg_width (x : Job) (a : ℕ) (h : a≤x.cap) :
    width (Elliptic.input x.B x.target x.L x.cap a)≤dataRoom x := by
  have := Genus.width_num x.cap
  have := Genus.width_num x.target
  have := Genus.width_num x.L
  have := Genus.width_num x.B
  have := Genus.width_num a
  have := Nat.size_le_size h
  have := BitYPre.size_self x.B
  have := BitYPre.size_self x.L
  simp only [Elliptic.input,Elliptic.cfg,TreeIO.pair_width,dataRoom,size]
  omega

theorem mid_width (q : Bool) (x : Job) {u : Tree x.a} (ok : shape u) :
    width (middle q x u) ≤ middleRoom x := by
  unfold middle middleRoom
  rw [TreeIO.pair_width]
  exact Nat.add_le_add_right (Nat.add_le_add (req_width q x) (width_reached ok)) _

end BitTape.ScreenReport
