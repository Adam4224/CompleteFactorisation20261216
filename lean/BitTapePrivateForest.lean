module

public import BitTapePrivateForestPath
public import BitYPreWalk
import all BitCantorPaidTreeBound

@[expose] public section

/-! A fixed fair multitape block for an entire bounded cofactor walk. The
compiler is used only on deterministic local control with small work state. -/
noncomputable section
namespace BitTape.Private.Forest
open BitXCode (T num smallTree)
open BitYCost (Within Call)
open TreeIO (width state)
open BitYBackend (Rate Cost)
open BitCantorPaidTreeBound (potential)
open private positive from BitCantorPaidTreeBound

def bootBody : T := reportM
  (.mk (.fst .arg) (.mk (.mk (.literal .nil) (.snd .arg)) (.literal .nil))) true

def bootCode := T.pair bootBody .nil

theorem boot_call (cfg : T) (h a : ℕ) :
    Call bootCode (request cfg h a) (.pair (askState cfg h a .nil) (.bit true)) 30 := by
  apply Call.body
  have o : Within .arg (TreeIO.frame bootBody (request cfg h a) .nil) (request cfg h a) 2 := Within.arg
  exact (Within.mk (Within.mk o.left (Within.mk (Within.mk Within.literal o.right) Within.literal)) Within.literal).mono
    (by decide)

def program (skip : Bool) (P : Draw.Block Port) := (TreeIO.body bootCode).draw.seq ((step skip P).again .second)

def room (cfg : T) (A H a : ℕ) := width cfg+1+unitWidth A H*(potential a+1)

def price (skip : Bool) (cfg : T) (A H U a : ℕ) :=
  let M := room cfg A H a
  (3*potential a+1)*localPrice skip A H M U+TreeIO.cubic bootCode (80*M+80)+2

theorem exec {P : Draw.Block Port} {cfg : T} {node : Node} {skip : Bool} {A H U : ℕ}
    (policy : Admits P cfg node A H U) (hu : 1≤U) {h a : ℕ} (hh : h≤H) (ha : a≤A)
    (p : 0<a) {w s : List Bool} {t : SmallPart.Tree a} (hit : walk node skip h a p w=some (t,s)) :
    ∃ u, w=u++s ∧ (program skip P).Exec (state (request cfg h a) true)
      (state (smallTree t) false) u (price skip cfg A H U a) := by
  let M := room cfg A H a
  have room_ok : Space A H M cfg .nil a := le_rfl
  have x := (req_width ha hh cfg).trans (show width cfg+unitWidth A H≤M by have := space_unit room_ok; omega)
  have y := space_old room_ok ha hh
  have n : TreeIO.visits (request cfg h a) (askState cfg h a .nil) 30≤80*M+80 := by unfold TreeIO.visits; omega
  have boot := (TreeIO.one (boot_call cfg h a)).mono (TreeIO.cubic_bound _ _ _ _ _ _ n)
  obtain ⟨tw,u,wu,run⟩ := traversal (skip:=skip) policy hu hh ha p room_ok hit
  have wt : width (smallTree t)≤M := by
    unfold M room
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have ret := return_round (P:=P) (skip:=skip) (A:=A) (H:=H) hu (space_pos room_ok)
    (space_return room_ok tw) wt (by decide) (finish_nil cfg (smallTree t) _)
  have stop := (run.trans ret).exit rfl
  rw [List.append_nil] at stop
  have path := boot.draw.seq stop
  rw [List.nil_append] at path
  refine ⟨u,wu,path.mono ?_⟩
  dsimp only [price,M]
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem price_rate {X : ℕ→Type} {a : ℝ} {A H U G : Cost X} {cfg : ∀ N, X N→T} (skip : Bool)
    (ha : Rate 0 fun N x=>(A N x).size) (hh : Rate 0 fun N x=>(H N x).size)
    (hg : Rate 0 fun N x=>(G N x).size) (hc : Rate 0 fun N x=>width (cfg N x)) (hu : Rate a U) :
    Rate a (fun N x=>price skip (cfg N x) (A N x) (H N x) (U N x) (G N x)) := by
  let c := Rate.c (X:=X)
  have pot : Rate (X:=X) 0 (fun N x=>potential (G N x)) :=
    (((c 2).left hg).add (c 1)).mono (Filter.Eventually.of_forall fun N x=>BitYPre.potential_size (G N x))
  have span : Rate (X:=X) 0 (fun N x=>unitWidth (A N x) (H N x)) := (c 100).left ((ha.add hh).add (c 1))
  have mem : Rate (X:=X) 0 (fun N x=>room (cfg N x) (A N x) (H N x) (G N x)) :=
    (hc.add (c 1)).add (by simpa only [add_zero] using span.mul (pot.add (c 1)))
  have lap := rate skip ha hh mem hu
  have n := ((c 3).left pot).add (c 1)
  have boot : Rate (X:=X) 0 (fun N x=>TreeIO.cubic bootCode (80*room (cfg N x) (A N x) (H N x) (G N x)+80)) :=
    by simpa only [add_zero] using TreeIO.cubic_rate bootCode (((c 80).left mem).add (c 80))
  have work : Rate a (fun N x=>(3*potential (G N x)+1)*localPrice skip (A N x) (H N x)
      (room (cfg N x) (A N x) (H N x) (G N x)) (U N x)) := by
    simpa only [zero_add] using n.mul lap
  exact (work.add (boot.widen hu.sign)).add ((c 2).widen hu.sign)

end BitTape.Private.Forest
#print axioms BitTape.Private.Forest.exec
