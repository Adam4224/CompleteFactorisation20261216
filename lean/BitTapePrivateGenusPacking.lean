module

public import BitTapePrivateGenusPlan
public import BitTapePrivateGenusScan
public import BitTapeSuspend

@[expose] public section

/-! Node packing keeps the binary packet counter separate from the
optional cofactor outcome. Only one short node is ever serialized. -/
noncomputable section
namespace BitTape.Private.Genus
open BitXCode (T num)
open BitYCost (Within Call)
open BitYPre (outcomeTree reportedTree)
open SmallFactorBranch (Divisor)
open SmallFactorDispatcher (Outcome)
open TreeIO (token width)
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

def packed (a z d : ℕ) (v : T) := T.pair v (params a z d)
def sealBody := T.app (.lam (.mk (.mk (.fst .arg) (.snd (.fst .outer))) (.literal .nil)))
  (.app (.literal prepCode) .arg)
def sealCode := T.pair sealBody .nil

theorem seal_run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {a : ℕ} (pos : 0<a) (z c : ℕ) :
    let s := SmallFactorLiteralPrepare.prepareWith NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh) a z pos
    Call sealCode (prepRequest a z c) (.pair (packed a z c (planned s)) (.bit false)) (prepVisits a+20) := by
  dsimp only
  apply Call.body
  have arg : Within .arg (TreeIO.frame sealBody (prepRequest a z c) .nil) (prepRequest a z c) 2 := Within.arg
  have prep := (prep_call rh grh pos z c).run Within.literal arg
  exact (Within.app Within.lam prep (Within.mk (Within.mk Within.arg.left Within.outer.left.right) Within.literal)).mono
    (by omega)

def present : T → Bool
  | .nil=>false
  | .pair ..=>true

def branch (x : T) := T.branch x (.literal (num 0)) (.literal (num 1))
def serialize (x : T) := T.app (.literal (.pair TreeIO.write .nil)) (.mk x (.literal .nil))

theorem writes {x v ρ : T} {n : ℕ} (r : Within x ρ v n) :
    Within (serialize x) ρ (num (token v)) (n+40*width v+10) := by
  have h := TreeIO.writes v [] .nil
  rw [List.append_nil,←TreeIO.number] at h
  exact (Within.app Within.literal (Within.mk r Within.literal) h).mono (by omega)

def selectA : T :=
  let s := T.snd (.fst .arg)
  .mk (.fst s) (serialize (.mk (.fst s) (.fst (.snd s))))
def selectB : T :=
  let s := T.snd (.fst .arg)
  let n := T.snd (.snd s)
  .mk (serialize n) (branch n)
def selectF : T := .mk (branch (.fst (.fst .arg))) (.literal .nil)

def projectionA := T.pair selectA .nil
def projectionB := T.pair selectB .nil
def projectionF := T.pair selectF .nil

def packet (a z : ℕ) := T.pair (num a) (num z)

def selectFee (a z d : ℕ) := 1000*(a.size+z.size+d.size+1)

theorem packet_width (a z : ℕ) : width (packet a z)≤4*(a.size+z.size)+3 := by
  have ha := BitTape.Genus.width_num a
  have hz := BitTape.Genus.width_num z
  simp only [packet,TreeIO.pair_width]
  omega

theorem rawA (a z d : ℕ) (v : T) : Call projectionA (.pair (packed a z d v) (num 0))
    (.pair (num a) (num (token (packet a z)))) (selectFee a z d) := by
  apply Call.body
  have s : Within .arg (TreeIO.frame selectA (.pair (packed a z d v) (num 0)) .nil) _ 2 := .arg
  have p := s.left.right
  have h := packet_width a z
  unfold packet at h
  exact (Within.mk p.left (writes (p.left.mk p.right.left))).mono (by unfold selectFee; omega)

theorem rawB (a z d : ℕ) (v : T) : Call projectionB (.pair (packed a z d v) (num 0))
    (.pair (num (token (num d))) (num (decide (0<d)).toNat)) (selectFee a z d) := by
  apply Call.body
  have s : Within .arg (TreeIO.frame selectB (.pair (packed a z d v) (num 0)) .nil) _ 2 := .arg
  have p := s.left.right.right.right
  have h := BitTape.Genus.width_num d
  cases d with
  | zero =>
    have t := p
    rw [BitXCode.num_zero] at t
    exact (Within.mk (writes p) (t.no Within.literal)).mono (by unfold selectFee;omega)
  | succ d =>
    exact (Within.mk (writes p) (p.positive (Nat.succ_pos _) Within.literal)).mono (by unfold selectFee;omega)

theorem rawF (a z d : ℕ) (v : T) : Call projectionF (.pair (packed a z d v) (num 0))
    (.pair (num (present v).toNat) (num 0)) 20 := by
  apply Call.body
  have s : Within .arg (TreeIO.frame selectF (.pair (packed a z d v) (num 0)) .nil) _ 2 := .arg
  cases v with
  | nil => exact (Within.mk (s.left.left.no Within.literal) Within.literal).mono (by decide)
  | pair x y => exact (Within.mk (s.left.left.yes Within.literal) Within.literal).mono (by decide)

def chooseResult (v : T) (g : ℕ) : T :=
  match v with
  | .nil => if g=0 then .pair (.tag 4) (.pair .nil .nil) else .pair (.tag 2) (.pair (num g) .nil)
  | .pair x y => .pair x y

def endBody : T :=
  let v := T.fst (.fst .arg)
  let d := T.snd .arg
  let final := T.branch v (.branch d (.literal (.pair (.tag 4) (.pair .nil .nil))) (response 2 d)) v
  .mk (serialize final) (.literal .nil)
def endCode := T.pair endBody .nil

theorem ends (a z c : ℕ) (v : T) (d : ℕ) :
    Call endCode (.pair (packed a z c v) (num d)) (.pair (num (token (chooseResult v d))) (num 0))
      (40*width (chooseResult v d)+50) := by
  apply Call.body
  have s : Within .arg (TreeIO.frame endBody (.pair (packed a z c v) (num d)) .nil) _ 2 := .arg
  cases v with
  | nil =>
    cases d with
    | zero =>
      simp only [chooseResult,ite_true]
      have dd := s.right
      rw [BitXCode.num_zero] at dd
      exact (Within.mk (writes (s.left.left.no (dd.no Within.literal))) Within.literal).mono (by omega)
    | succ d =>
      simp only [chooseResult,ite_eq_right (Nat.succ_ne_zero d)]
      have yes := Within.mk (Within.literal (y:=T.tag 2)) (Within.mk s.right (Within.literal (y:=.nil)))
      exact (Within.mk (writes (s.left.left.no (s.right.positive (Nat.succ_pos _) yes))) Within.literal).mono (by omega)
  | pair x y =>
    simp only [chooseResult]
    exact (Within.mk (writes (s.left.left.yes s.left.left)) Within.literal).mono (by omega)

end BitTape.Private.Genus
