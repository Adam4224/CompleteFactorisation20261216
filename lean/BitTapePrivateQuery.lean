module

public import BitTapeMove
public import BitTapeOrderControl
public import BitTapeTreeLoop

@[expose] public section

/-! Local movement and a two-value tree call. The long caller tape is
outside the subroutine. Transfers push onto an arbitrary existing tail. -/
namespace BitTape.Private.Move

def swapRule : Rule Bool Cell Bool
  | true,v =>
    match v false with
    | some c => (true,fun | false => .pop | true => .push c)
    | none => (false,fun _ => .stay)
  | false,_ => (false,fun _ => .stay)

def bank (x z : List Cell) : Store Bool Cell
  | false => x
  | true => z

theorem swap_run (x z : List Cell) :
    Runs swapRule true (bank x z) false (bank [] (x.reverse++z)) (x.length+1) := by
  induction x generalizing z with
  | nil => exact .one rfl (fun _=>rfl)
  | cons c x ih =>
    have step : Runs swapRule true (bank (c::x) z) true (bank x (c::z)) 1 :=
      .one rfl (fun i=>by cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_left_comm 1,Nat.add_assoc] using step.trans (ih (c::z))

def swap : Block Bool := (Sweep.identity Bool).call swapRule true false (fun _ => rfl)

theorem swap_exec (x z : List Cell) :
    swap.Exec (bank x z) (bank [] (x.reverse++z)) (x.length+1) :=
  (Sweep.identity Bool).invoke (fun _ => rfl) (swap_run x z) (fun _=>rfl) (fun _=>rfl)
    (by intro i h; cases h)

def wire {I : Type} [DecidableEq I] (src dst : I) (ne : src≠dst) : Link Bool I where
  toSlot i := if i then some dst else some src
  fromSlot i := if i=src then some false else if i=dst then some true else none
  forward := by rintro (_|_) i h <;> cases h <;> simp [Ne.symm ne]
  backward := by intro i b h; split_ifs at h <;> cases h <;> subst i <;> rfl

def turn {I : Type} [DecidableEq I] (src dst : I) (ne : src≠dst) := (wire src dst ne).subcall swap

theorem turn_exec {I : Type} [DecidableEq I] {m s : Store I Cell} (src dst : I) (ne : src≠dst)
    {x z : List Cell} (a : m src=x) (b : m dst=z) (done : s src=[])
    (out : s dst=x.reverse++z) (same : ∀ i,i≠src→i≠dst→m i=s i) :
    (turn src dst ne).Exec m s (x.length+1) := by
  apply (wire src dst ne).subrun (swap_exec x z)
  · rintro (_|_) <;> simp [wire,Link.get,bank,a,b]
  · rintro (_|_) <;> simp [wire,Link.get,bank,done,out]
  · intro i e
    simp only [wire] at e
    split_ifs at e
    exact same i (by assumption) (by assumption)

end BitTape.Private.Move

namespace BitTape.Private.Query
open BitXCode (T)
open BitYCost (Call)
open BitTape.Pair (Port setup)
open TreeIO (tape width)
open BitTape.Compact (bin)

def finish (_ : View Port Cell) (i : Port) : Cmd Cell :=
  match i with
  | .first => .push (.bit false)
  | .second => .push (.bit true)
  | _ => .stay

def attach := (Move.turn Port.arg .first (by decide)).seq (Order.Control.one finish)

def mount : Link Port Port where
  toSlot
    | .x => some .first
    | .second => some .second
    | _ => none
  fromSlot
    | .first => some .x
    | .second => some .second
    | _ => none
  forward := by intro i j e; cases i <;> cases e <;> rfl
  backward := by intro i j e; cases i <;> cases e <;> rfl

def input (h x : T) := setup (tape h) (tape x).reverse [] []
def output (h y : T) (b : Bool) := setup (tape h) [] (tape y) (bin b.toNat)
def block (p : T) := ((Block.copy Port.x .first (by decide)).seq attach).seq (mount.subcall (TreeIO.body p))
def fee (p h x y : T) (b : Bool) (n : ℕ) := 3*width h+width x+10+TreeIO.bill p (.pair x h) y b n

theorem exec {p h x y : T} {b : Bool} {n : ℕ} (call : Call p (.pair x h) (.pair y (.bit b)) n) :
    (block p).Exec (input h x) (output h y b) (fee p h x y b n) := by
  let s := setup (tape h) (tape x).reverse (tape h) []
  let t := setup (tape h) [] (tape x++tape h) []
  let u := setup (tape h) [] (tape (.pair x h)) (bin 1)
  have a : (Block.copy Port.x .first (by decide)).Exec (input h x) s (3*(tape h).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl
      (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have z : (tape x).reverse.reverse++tape h=tape x++tape h := by rw [List.reverse_reverse]
  have d : (Move.turn Port.arg .first (by decide)).Exec s t ((tape x).reverse.length+1) :=
    Move.turn_exec _ _ (by decide) rfl rfl rfl z.symm
      (by intro i e g; cases i <;> first | rfl | exact (e rfl).elim | exact (g rfl).elim)
  have f : (Order.Control.one finish).Exec t u 1 := by
    apply Order.Control.exec
    intro i
    cases i <;> first | rfl | simp [finish,t,u,tape,TreeIO.word,bits,setup,Cmd.act]
  have g : (mount.subcall (TreeIO.body p)).Exec u (output h y b) (TreeIO.bill p (.pair x h) y b n) :=
    mount.subrun (TreeIO.one call) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> rfl) (by intro i e; cases i <;> first | rfl | cases e)
  refine ((a.seq (d.seq f)).seq g).mono ?_
  simp only [List.length_reverse,TreeIO.tape_len,fee]
  omega

end BitTape.Private.Query
#print axioms BitTape.Private.Query.exec
