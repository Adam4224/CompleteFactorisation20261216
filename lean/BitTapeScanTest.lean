module

public import BitTapeTreeCubic
public import BitTapeScanBase

@[expose] public section

/-! A physical implementation of prefix detection for an arbitrary
bounded reader. The exact prefix, including the last consumed bit,
is retained for the next phase. The result tree is never expanded. -/
noncomputable section
namespace BitTape.ScanReader
open BitXCode (T)
open BitYCost (Within Call)
open BitTape.Pair (Port setup)
open TreeIO (width tape frame)
open FairStoppedSuffix (Reader)
open Observe (Parses)
open BitYBackend (Rate Cost)
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 23000
variable {A : Type} {p h : T} {c : ℕ} {r : Reader A} {a : A} {w t u : List Bool}

def buffer (h : T) (w : List Bool) := T.pair (.bits w.reverse) h
def testBody (p : T) : T :=
  let w := T.app (.lam reverseCode) (.mk (.fst .arg) (.literal .nil))
  let y := T.app (.literal (.pair p .nil)) (.mk (.snd .arg) w)
  .mk .arg (.branch y (.literal (.bit true)) (.literal (.bit false)))
def code (p : T) := T.pair (testBody p) .nil
def visits (c n : ℕ) := c+24*n+60

theorem test (g : Parses r p h c) (w : List Bool) :
    Call (code p) (buffer h w) (.pair (buffer h w) (.bit (r.read w).isNone))
      (visits c w.length) := by
  obtain ⟨v,f,eq⟩ := g w
  let ρ := T.pair (buffer h w) (code p)
  have a : Within .arg ρ (buffer h w) 2 := Within.arg
  have m := reverse w.reverse [] ρ
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at m
  have u := Within.app Within.lam (Within.mk a.left Within.literal) m
  have b := Within.app Within.literal (Within.mk a.right u) f
  refine ⟨testBody p,.nil,rfl,?_⟩
  cases v with
  | nil =>
    rw [eq.mp rfl]
    exact (a.mk (b.no Within.literal)).mono (by unfold visits;omega)
  | pair x y =>
    have e : (r.read w).isNone=false := by
      cases h' : r.read w with
      | some => rfl
      | none => cases eq.mpr h'
    rw [e]
    exact (a.mk (b.yes Within.literal)).mono (by unfold visits;omega)

def limit (c : ℕ) := 10*c+1
def room (z c : ℕ) := 80*(4*limit c+z+2)+visits c (limit c)+40
def fee (p : T) (z c : ℕ) := TreeIO.cubic (code p) (room z c)
def query (p : T) := link.subcall (TreeIO.body (code p))
def lap (p : T) := Offer.block.seq (query p).draw
def process (p : T) := (query p).draw.seq ((lap p).again .second)
def work (p : T) (z c : ℕ) := fee p z c+1+(limit c*(fee p z c+9)+1)
def current (r : Reader A) (h : T) (w : List Bool) := state w (buffer h w) (r.read w).isNone
def waiting (h : T) (w : List Bool) := state w (buffer h w) true
def stopped (h : T) (w : List Bool) := state w (buffer h w) false

theorem ask (g : Parses r p h c) (len : w.length≤limit c) :
    (query p).Exec (waiting h w) (current r h w) (fee p (width h) c) := by
  have b : width (buffer h w) ≤ 4*limit c+width h+2 := by
    unfold buffer
    rw [TreeIO.pair_width]
    have f := Genus.width_bits w.reverse
    rw [List.length_reverse] at f
    omega
  have l : TreeIO.visits (buffer h w) (buffer h w) (visits c w.length)≤room (width h) c := by
    unfold TreeIO.visits room visits
    omega
  apply link.subrun ((TreeIO.one (test g w)).mono (TreeIO.cubic_bound _ _ _ _ _ _ l))
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i e;cases i <;> first | rfl | cases e

theorem step (g : Parses r p h c) (b : Bool) (len : (w++[b]).length≤limit c) :
    (lap p).Exec (waiting h w) (current r h (w++[b])) [b] (6+1+fee p (width h) c) := by
  have push : Offer.block.Exec (waiting h w) (waiting h (w++[b])) [b] 6 := by
    unfold waiting state buffer
    rw [List.reverse_append]
    exact Offer.exec h w.reverse b
  exact push.seq (ask g len).draw

end BitTape.ScanReader
#print axioms BitTape.ScanReader.step
