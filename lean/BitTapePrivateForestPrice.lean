module

public import BitTapePrivateForestRound
public import BitTapeTreeCubic
public import BitTapeGenusWord
public import BitCantorPaidTreeBound
public import Batteries.Tactic.OpenPrivate
import all BitCantorPaidTreeBound

@[expose] public section

/-! The expensive node is run once per active request. All control has a
polynomial fee depending only on the width of its live local stack. -/
noncomputable section
namespace BitTape.Private.Forest
open BitXCode (T num smallTree)
open BitYCost (Call Within)
open TreeIO (width state cubic cubic_bound)
open BitYBackend (Rate Cost)
open BitYPre (outcomeTree)
open SmallFactorDispatcher (Outcome leaf)
open BitCantorPaidTreeBound (potential)
open private split_room power_room positive from BitCantorPaidTreeBound

theorem fee_mono {a h A H : ℕ} (ha : a≤A) (hh : h≤H) :
    commitFee a h≤commitFee A H := by
  have s := Nat.size_le_size ha
  have t := Nat.size_le_size hh
  unfold commitFee nodeFee BitYPre.walkWork
  gcongr

def window (A H M : ℕ) := 200*M+prepareFee A+commitFee A H+300

def localPrice (skip : Bool) (A H M U : ℕ) :=
  let W := window A H M
  13*M+cubic (prepareCode skip) W+cubic commitCode W+U+50

theorem rate {X : ℕ→Type} {a : ℝ} {A H M U : Cost X} (skip : Bool)
    (ha : Rate 0 fun N x=>(A N x).size) (hh : Rate 0 fun N x=>(H N x).size)
    (hm : Rate 0 M) (hu : Rate a U) : Rate a (fun N x=>localPrice skip (A N x) (H N x) (M N x) (U N x)) := by
  let c := Rate.c (X:=X)
  have prepare : Rate (X:=X) 0 (fun N x=>prepareFee (A N x)) := ((c 100).left ha).add (c 1000)
  have q : Rate (X:=X) 0 (fun N x=>(A N x).size*(159*(A N x).size+192)) := by
    simpa only [add_zero] using ha.mul (((c 159).left ha).add (c 192))
  have r := ((((q.add ((c 100).left ha)).add ((c 100).left hh)).add (c 700)).add (c 400)).add (c 1000)
  have call : Rate (X:=X) 0 (fun N x=>commitFee (A N x) (H N x)) := by simpa only [commitFee,nodeFee,BitYPre.walkWork] using r
  have w : Rate (X:=X) 0 (fun N x=>window (A N x) (H N x) (M N x)) :=
    ((((c 200).left hm).add prepare).add call).add (c 300)
  have p : Rate (X:=X) 0 (fun N x=>cubic (prepareCode skip) (window (A N x) (H N x) (M N x))) :=
    by simpa only [add_zero] using TreeIO.cubic_rate (prepareCode skip) w
  have k : Rate (X:=X) 0 (fun N x=>cubic commitCode (window (A N x) (H N x) (M N x))) :=
    by simpa only [add_zero] using TreeIO.cubic_rate commitCode w
  exact ((((c 13).left hm).add p).add k).widen hu.sign |>.add hu |>.add ((c 50).widen hu.sign)

theorem round_bound {skip ask active : Bool} {A H M U n u v : ℕ}
    {old req reply new : T} (a : width old≤M) (b : width req≤M) (c : width reply≤M) (d : width new≤M)
    (e : u≤prepareFee A) (f : v≤commitFee A H) (g : n≤U) :
    roundFee skip old req reply new ask active u v n+2≤localPrice skip A H M U := by
  have x : TreeIO.visits old req u≤window A H M := by unfold TreeIO.visits window; omega
  have y : TreeIO.visits (.pair reply old) new v≤window A H M := by
    unfold TreeIO.visits window
    rw [TreeIO.pair_width]
    omega
  have prep := cubic_bound (prepareCode skip) old req ask u _ x
  have commit := cubic_bound commitCode (.pair reply old) new active v _ y
  unfold roundFee localPrice prepFee commitPrice Query.fee
  dsimp only
  omega

theorem active_ne (x : T) : state x true Pair.Port.second ≠ [] := by
  change [Cell.bit true] ≠ []
  simp

theorem half_round {P : Draw.Block Pair.Port} {skip active : Bool} {A H M U u v : ℕ}
    {old new : T} (a : width old≤M) (b : width new≤M) (hm : 1≤M) (hu : 1≤U)
    (e : u≤prepareFee A) (f : v≤commitFee A H)
    (p : Call (prepareCode skip) old (.pair .nil (.bit false)) u)
    (q : Call commitCode (.pair .nil old) (.pair new (.bit active)) v) :
    (step skip P).Travel .second (state old true) (state new active) [] (localPrice skip A H M U) := by
  have h := (idle P p q).travel (active_ne old)
  exact h.mono (round_bound a (by simpa only [TreeIO.nil_width] using hm)
    (by simpa only [TreeIO.nil_width] using hm) b e f hu)

theorem draw_round {P : Draw.Block Pair.Port} {skip : Bool} {A H M U n u v : ℕ}
    {old req res new : T} {w : List Bool}
    (a : width old≤M) (r : width req≤M) (s : width res≤M) (b : width new≤M)
    (e : u≤prepareFee A) (f : v≤commitFee A H) (g : n≤U)
    (p : Call (prepareCode skip) old (.pair req (.bit true)) u)
    (h : P.Exec (state req true) (state res false) w n)
    (q : Call commitCode (.pair res old) (.pair new (.bit true)) v) :
    (step skip P).Travel .second (state old true) (state new true) w (localPrice skip A H M U) :=
  ((go p h q).travel (active_ne old)).mono (round_bound a r s b e f g)

end BitTape.Private.Forest
