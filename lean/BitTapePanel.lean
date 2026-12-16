module

public import BitTapeChoice
public import BitTapeEngine
public import BitTapeSampleWord

@[expose] public section

/-! Three binary arguments share the public tape layout of the compact
interpreter. A zero packet authorises one run. On the other branch the
large binary number is discarded without computing its unary expansion. -/
noncomputable section
namespace BitTape.Panel
open BitTape.Compact (Stack bin setup source output)
open BitXHeap (encode)
open BitZPrice (index)
open BitYCutoff (f)
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

def load (N k : ℕ) := setup (bin N) [] [] (bin k) [] []
def active (N j b : ℕ) (yes : Bool) :=
  setup (bin N) (bin j) (bin b) (Thin.mark yes) [] []

def clockLink : Link Pair.Port Stack where
  toSlot
    | .x => some (.x)
    | .arg => some (.clock)
    | .first => some (.j)
    | .second => some (.f)
  fromSlot
    | .x => some (.x)
    | .clock => some (.arg)
    | .j => some (.first)
    | .f => some (.second)
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro t i h; cases t <;> cases h <;> rfl

def coinLink : Link Bool Stack where
  toSlot
    | false => some .f
    | true => some .clock
  fromSlot
    | .f => some false
    | .clock => some true
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro t i h; cases t <;> cases h <;> rfl

def unitLink (i : Stack) : Link Unit Stack where
  toSlot _ := some i
  fromSlot t := if t=i then some () else none
  forward := by intro a t h; cases h; simp
  backward := by intro t a h; split at h <;> cases h; simp_all

def pushRule (c : Cell) : Rule Unit Cell Bool
  | false,_ => (true,fun _ => .push c)
  | true,_ => (true,fun _ => .stay)
theorem stopped (c : Cell) : Stopped (pushRule c) true := fun _ => rfl
def push (i : Stack) (c : Cell) := (unitLink i).call (pushRule c) false true (stopped c)

theorem push_exec (i : Stack) (c : Cell) {m s : Store Stack Cell}
    (e : c::m i=s i) (same : ∀ t,t≠i → m t=s t) : (push i c).Exec m s 1 := by
  have a : Runs (pushRule c) false (fun _ => m i) true (fun _ => s i) 1 := .one rfl (fun _ => e)
  apply (unitLink i).invoke (stopped c) a (fun _ => rfl) (fun _ => rfl)
  intro t h
  exact same t (by intro eq; simp [unitLink,eq] at h)

def flip (P : Engine) := coinLink.drawSub P.gate.block
def prepare (P : Engine) := (clockLink.subcall Clock.engine.block).draw.seq (flip P)
def width (P : Engine) (N k : ℕ) := P.gate.depth*(f k N).size
def prepCost (N k : ℕ) := (N.size+k+2)^Clock.engine.degree+1+(4*(f k N).size+2)

theorem prep (P : Engine) (N k : ℕ) (pos : 0<N) (w : List Bool) (size : w.length=width P N k) :
    (prepare P).Exec (load N k) (active N (index k N) (f k N) (Thin.wins w)) w (prepCost N k) := by
  have a := clockLink.subrun (Clock.engine.run N k pos) (m:=load N k)
    (s:=source N (index k N) (f k N))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have v := P.gate.exec (bin (f k N)) w (by rw [Compact.bin_len]; exact size)
  rw [Compact.bin_len] at v
  have b := coinLink.drawRun v (m:=source N (index k N) (f k N))
    (s:=active N (index k N) (f k N) (Thin.wins w))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact a.draw.seq b

def reject : Block Stack :=
  ((Block.clear .j).seq (Block.clear .f)).seq (push .flag (.bit false))

theorem reject_exec (N j b : ℕ) :
    reject.Exec (active N j b false) (Compact.output N none) (j.size+b.size+7) := by
  have a := Block.clear_exec (m:=active N j b false) (s:=source N 0 b)
    (a:=bin j) .j rfl rfl (by intro i h; cases i <;> first | rfl | cases (h rfl))
  have u := Block.clear_exec (m:=source N 0 b) (s:=source N 0 0)
    (a:=bin b) .f rfl rfl (by intro i h; cases i <;> first | rfl | cases (h rfl))
  have c := push_exec (m:=source N 0 0) (s:=Compact.output N none) .flag (.bit false)
    rfl (by intro i h; cases i <;> first | rfl | cases (h rfl))
  rw [Compact.bin_len] at a u
  exact ((a.seq u).seq c).mono (by omega)

end BitTape.Panel
#print axioms BitTape.Panel.prep
