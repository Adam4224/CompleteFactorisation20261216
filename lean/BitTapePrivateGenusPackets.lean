module

public import BitTapePreAttempt
public import BitTapePrivateQuery
public import BitTapeDFSLoop
public import BitTapeChoice

@[expose] public section

/-! Consume every reserved genus packet and retain the first divisor.
Once a divisor is held, subsequent packets are read and discarded. -/
noncomputable section
namespace BitTape.Private.Genus.Packets
open BitXCode (T num predCode)
open BitYCost (Within Call)
open TreeIO (tape width state)
open BitTape.Compact (bin)
open BitYPre (pred_visit)
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

inductive Port where
  | x | packet | held | localState | active | flag | buffer | frozen
  deriving DecidableEq

instance : Fintype Port := ⟨{.x,.packet,.held,.localState,.active,.flag,.buffer,.frozen},by intro i; cases i <;> simp⟩

def bank (a z : ℕ) (d loop x f b : List Cell) (stop : Bool) : Store Port Cell
  | .x => bin a
  | .packet => tape (.pair (num a) (num z))
  | .held => d
  | .localState => x
  | .active => loop
  | .flag => f
  | .buffer => b
  | .frozen => bin stop.toNat

def ready (a z l answer : ℕ) (stop : Bool) := bank a z (bin answer) (bin (decide (0<l)).toNat)
  (tape (num l)) [] [] stop

def outer (skip : Bool) : Link Pre.Port Port where
  toSlot
    | .x => some .x
    | .packet => some .packet
    | .d => some (if skip then .buffer else .held)
    | .flag => some .flag
  fromSlot
    | .x => some .x
    | .packet => some .packet
    | .held => if skip then none else some .d
    | .buffer => if skip then some .d else none
    | .flag => some .flag
    | _ => none
  forward := by intro i j h; cases skip <;> cases i <;> cases h <;> rfl
  backward := by intro j i h; cases skip <;> cases j <;> cases h <;> rfl

def decLink : Link Pair.Port Port where
  toSlot
    | .x => some .localState
    | .second => some .active
    | _ => none
  fromSlot
    | .localState => some .x
    | .active => some .second
    | _ => none
  forward := by intro i j e; cases i <;> cases e <;> rfl
  backward := by intro j i e; cases j <;> cases e <;> rfl

def decBody : T := .app (.lam (.mk .arg (.branch .arg (.literal .nil) (.literal (.bit true)))))
  (.app predCode .arg)
def decCode := T.pair decBody .nil

theorem decrement (l : ℕ) : Call decCode (num (l+1)) (.pair (num l) (.bit (decide (0<l)))) (15*(l+1).size+60) := by
  apply Call.body
  let e := TreeIO.frame decBody (num (l+1)) .nil
  let follow := T.mk .arg (.branch .arg (.literal .nil) (.literal (.bit true)))
  have arg : Within .arg e (num (l+1)) 2 := .arg
  have p := pred_visit arg
  rw [Nat.add_sub_cancel] at p
  have n : Within .arg (TreeIO.frame follow (num l) e) (num l) 2 := .arg
  cases l with
  | zero =>
    rw [BitXCode.num_zero] at n
    exact (Within.app Within.lam p (n.mk (n.no Within.literal))).mono (by omega)
  | succ l =>
    exact (Within.app Within.lam p (n.mk (n.positive (Nat.succ_pos _) Within.literal))).mono (by omega)

def decrementBlock := decLink.subcall (TreeIO.body decCode)
def decFee (D : ℕ) := TreeIO.fee decCode (30*D+90)

theorem decrement_run {a z l d D : ℕ} {f : Bool} (fit : (l+1).size≤D) :
    decrementBlock.Exec (ready a z (l+1) d f) (ready a z l d f) (decFee D) := by
  have u := TreeIO.one (decrement l)
  have h : (l+1).size ≥ l.size := Nat.size_le_size (Nat.le_succ _)
  have o := BitTape.Genus.width_num (l+1)
  have n := BitTape.Genus.width_num l
  have c := (TreeIO.each decCode).choose_spec (num (l+1)) (num l) (decide (0<l)) (15*(l+1).size+60)
  have r : TreeIO.bill decCode (num (l+1)) (num l) (decide (0<l)) (15*(l+1).size+60) ≤ decFee D :=
    (Nat.le_add_right _ 2).trans (c.trans (Nat.pow_le_pow_left (by omega) _))
  exact decLink.subrun (u.mono r) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i e;cases i <;> first | rfl | cases e)

def discard := ((outer true).drawSub Pre.sample).seq
  (((Block.clear Port.buffer).seq (Block.clear Port.flag)).draw)

def discardFee (a z : ℕ) := Pre.drawCost a z+50*a.size+10*z.size+30

theorem discard_run {a z l d : ℕ} {f : Bool} {w : List Bool} (len : w.length=8*a.size) :
    discard.Exec (ready a z l d f) (ready a z l d f) w (discardFee a z) := by
  let y := BitTape.Genus.input a z w
  let m := bank a z (bin d) (bin (decide (0<l)).toNat) (tape (num l)) (bin 1) (tape y) f
  let s := bank a z (bin d) (bin (decide (0<l)).toNat) (tape (num l)) (bin 1) [] f
  have read := (outer true).drawRun (m:=ready a z l d f) (s:=m) (Pre.draw len)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> first | rfl | cases e)
  have b : (Block.clear Port.buffer).Exec m s ((tape y).length+2) := Block.clear_exec _ rfl rfl
    (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have c : (Block.clear Port.flag).Exec s (ready a z l d f) 3 := Block.clear_exec _ (a:=bin 1) rfl rfl
    (by intro i e;cases i <;> first | rfl | exact (e rfl).elim)
  have h := read.seq (b.seq c).draw
  rw [List.append_nil] at h
  have b := BitTape.Genus.width_bits w
  have a₀ := BitTape.Genus.width_num a
  have z₀ := BitTape.Genus.width_num z
  refine h.mono ?_
  simp only [discardFee,TreeIO.tape_len,y,BitTape.Genus.input,TreeIO.pair_width]
  omega

def condition (v : View Port Cell) := (v .held).isSome || (v .frozen).isSome

def sample := Draw.Block.choose condition discard ((outer false).drawSub Pre.attempt)
def step := sample.seq decrementBlock.draw
def block := step.again .active

def fee (a z D : ℕ) := discardFee a z+Pre.price a z+decFee D+5

end BitTape.Private.Genus.Packets
