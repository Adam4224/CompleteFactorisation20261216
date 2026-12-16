module

public import BitTapePanelPlay
public import BitTapeDFSLoop

@[expose] public section

noncomputable section
namespace BitTape.Panel
open BitTape.Compact (Stack bin setup)
open BitXHeap (Safe)
open NativeLiteralPrimeTest (test)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

def inspectLink : Link Pair.Port Stack where
  toSlot
    | .x => some (.x)
    | .arg => some (.f)
    | .first => some (.j)
    | .second => some (.clock)
  fromSlot
    | .x => some (.x)
    | .f => some (.arg)
    | .j => some (.first)
    | .clock => some (.second)
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro t i h; cases t <;> cases h <;> rfl


def start (N : ℕ) := load N 0
def tested (N : ℕ) (p : Bool) := setup (bin N) (bin p.toNat) [] (bin N.size) [] []
def win (N : ℕ) (d : Option ℕ) := setup [] [] [] [] (Arena.payload N.size d) [.bit true]
def answer (N : ℕ) : Option (Option ℕ) → Store Stack Cell
  | none => start N
  | some d => win N d

def isPrime (v : View Stack Cell) := (v .j).isSome
def tidy := Draw.Block.choose yes (Block.clear .x).draw (Block.clear .flag).draw
def leaf : Block Stack := (((Block.clear .j).seq (Block.clear .clock)).seq
    (Block.clear .x)).seq (push .flag (.bit true))

def sample (P : Engine) :=
  (inspectLink.subcall Inspect.block).draw.seq
    (Draw.Block.choose isPrime leaf.draw ((options P).seq tidy))

theorem tested_exec (N : ℕ) :
    (inspectLink.subcall Inspect.block).Exec (start N) (tested N (test N)) (Inspect.price N) :=
  inspectLink.subrun (Inspect.exec N)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)

def leafPrice (N : ℕ) := 3+1+(N.size.size+2)+1+(N.size+2)+1+1

theorem leaf_exec (N : ℕ) : leaf.Exec (tested N true) (win N none) (leafPrice N) := by
  have a := Block.clear_exec (m:=tested N true) (s:=load N N.size) (a:=bin 1) .j rfl rfl
    (by intro i e; cases i <;> first | rfl | cases (e rfl))
  have b := Block.clear_exec (m:=load N N.size) (s:=start N) (a:=bin N.size) .clock rfl rfl
    (by intro i e; cases i <;> first | rfl | cases (e rfl))
  have c := Block.clear_exec (m:=start N) (s:=start 0) (a:=bin N) .x rfl rfl
    (by intro i e; cases i <;> first | rfl | cases (e rfl))
  have d := push_exec (m:=start 0) (s:=win N none) .flag (.bit true)
    rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
  rw [Compact.bin_len] at a b c
  exact ((a.seq b).seq c).seq d

def found (d : Option ℕ) : Option (Option ℕ) := d.map some

theorem tidy_exec (N : ℕ) (d : Option ℕ) :
    tidy.Exec (Compact.output N d) (answer N (found d)) [] (N.size+5) := by
  cases d with
  | none =>
    have a := Block.clear_exec (m:=Compact.output N none) (s:=start N)
      (a:=[.bit false]) .flag rfl rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
    apply Draw.Block.choose_no rfl
    exact a.draw.mono (by simp)
  | some d =>
    have a := Block.clear_exec (m:=Compact.output N (some d)) (s:=win N (some d))
      (a:=bin N) .x rfl rfl (by intro i e; cases i <;> first | rfl | cases (e rfl))
    rw [Compact.bin_len] at a
    have e := Draw.Block.choose_yes (cond:=yes) (D:=(Block.clear (.flag : Stack)).draw)
      (by rfl : yes (peek (Compact.output N (some d)))=true) a.draw
    exact e.mono (by omega)

def reply (P : Engine) (N : ℕ) (w : Stream) :=
  if test N then some none else found (play P N w).out
def read (P : Engine) (N : ℕ) (w : Stream) :=
  if test N then [] else (play P N w).coins
def price (P : Engine) (N : ℕ) (w : Stream) :=
  Inspect.price N+1+((if test N then leafPrice N else (play P N w).cost+1+(N.size+5))+2)

theorem sample_exec (P : Engine) (N : ℕ) (pos : 0<N) (w : Stream) :
    (sample P).Exec (start N) (answer N (reply P N w)) (read P N w) (price P N w) ∧
    Draw.Covers w 0 (read P N w) := by
  have a := tested_exec N
  cases e : test N <;> rw [e] at a <;>
    simp only [reply,price,read,e,Bool.false_eq_true,ite_false,ite_true]
  · have b := options_exec P N pos w
    have c := b.exec.seq (tidy_exec N _)
    rw [List.append_nil] at c
    refine ⟨?_,b.reads⟩
    exact a.draw.seq (Draw.Block.choose_no (cond:=isPrime) (P:=leaf.draw) rfl c)
  · exact ⟨a.draw.seq (Draw.Block.choose_yes (cond:=isPrime) (D:=(options P).seq tidy)
      rfl (leaf_exec N).draw),True.intro⟩

theorem reply_safe {P : Engine} {N : ℕ} {w : Stream} {d : Option ℕ}
    (pos : 0<N) (h : reply P N w=some d) :
    match d with
    | none => test N=true
    | some u => Safe N u := by
  unfold reply at h
  split at h
  next e => cases h; exact e
  next =>
    unfold found at h
    cases e : (play P N w).out <;> rw [e] at h <;> cases h
    exact (options_exec P N pos w).safe _ e

end BitTape.Panel
#print axioms BitTape.Panel.sample_exec
