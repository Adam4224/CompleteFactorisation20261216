module

public import BitTapePrivateObserve
public import BitTapeOrderControl
public import BitYPrivateEllipticDraw

@[expose] public section

/-! Exact consumption of the three independent rejection lanes. A short
prefix is never turned into a failed trial. Only the next bit is requested. -/
noncomputable section
namespace BitTape.Elliptic

open BitXCode (T num)
open BitYCost (Within Call)
open BitYPrivate (tripleVal tripleTape tripleConfig tripleCode triple_counted drawRound)
open BitYPre (packetAnswer)
open BitScreenArithmeticCursor (tripleInput triple_agrees)
open ReachedFastTrialDraft (tripleReader)
open BitTape.Pair (Port)
open TreeIO (width frame)
open Private.Observe (Ready work process)
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

def wake : Block Port := Order.Control.one fun _ => fun
  | .second => .push (.bit true)
  | _ => .stay

theorem wake_exec (x : T) : wake.Exec (TreeIO.state x false) (TreeIO.state x true) 1 :=
  Order.Control.exec _ _ _ (by intro i; cases i <;> rfl)

theorem fire {p x y : T} {b : Bool} {n w : ℕ}
    (c : Call p x (.pair y (.bit b)) n) (fit : width x+width y+n≤w) :
    (TreeIO.body p).Exec (TreeIO.state x true) (TreeIO.state y b) (TreeIO.fee p w) :=
  (TreeIO.one c).mono ((Nat.le_add_right _ 2).trans (((TreeIO.each p).choose_spec _ _ _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right fit 2) _)))

def header (n s : ℕ) (ctx : T) := T.pair (tripleConfig n n.size s) ctx
def before (n s : ℕ) (ctx : T) := T.pair .nil (header n s ctx)
def drawn {n : ℕ} (ctx : T) (v : Option (FastEllipticBits.Triple n)) :=
  T.pair ctx (packetAnswer tripleVal v)

def probeBody : T :=
  let read := T.app (.mk (.literal tripleCode) (.fst (.fst .arg))) (.snd .arg)
  .branch read (.literal .nil) (.mk (.snd (.fst .arg)) (.fst (.fst read)))
def probe := T.pair probeBody .nil
def probeCost (n s : ℕ) := 6*(s*drawRound n n.size s)+650
def limit (n s : ℕ) := 10*probeCost n s+1
def payloadRoom (n z : ℕ) := z+12*n.size+10
def out {n : ℕ} (ctx : T) : Option (Option (FastEllipticBits.Triple n) × List Bool) → T
  | none => .nil
  | some (v,_) => drawn ctx v

theorem probe_call (n s : ℕ) (ctx : T) (w : List Bool) :
    Within probeBody (frame probeBody (.pair (header n s ctx) (.bits w)) .nil)
      (out ctx ((tripleReader n n.size s).read w)) (probeCost n s) := by
  rw [triple_agrees]
  let e := frame probeBody (.pair (header n s ctx) (.bits w)) .nil
  have x : Within .arg e (.pair (header n s ctx) (.bits w)) 2 := Within.arg
  have a := Within.app (Within.mk (Within.literal (y:=tripleCode)) x.left.left)
    x.right (triple_counted n n.size s w)
  cases eq : tripleInput n n.size s w with
  | none =>
    rw [eq] at a
    exact (a.no Within.literal).mono (by unfold probeCost; omega)
  | some v =>
    rcases v with ⟨v,t⟩
    rw [eq] at a
    exact (a.yes (x.left.right.mk a.left.left)).mono (by unfold probeCost; omega)

theorem width_drawn {n : ℕ} (ctx : T) (v : Option (FastEllipticBits.Triple n)) :
    width (drawn ctx v) ≤ payloadRoom n (width ctx) := by
  cases v with
  | none => simp [drawn,packetAnswer,payloadRoom];omega
  | some v =>
    simp only [drawn,packetAnswer,tripleVal,TreeIO.pair_width,TreeIO.nil_width,payloadRoom]
    have small (x : Fin n) := (Genus.width_num x.val).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.size_le_size x.isLt.le)) 1)
    have := small v.1
    have := small v.2.1
    have := small v.2.2
    omega

theorem ready (n s : ℕ) (ctx : T) :
    Ready (tripleReader n n.size s) probe (header n s ctx)
      (probeCost n s) (limit n s) (payloadRoom n (width ctx)) (fun v y => y=drawn ctx v) := by
  intro w _
  refine ⟨_,Call.body (probe_call n s ctx w),?_⟩
  cases (tripleReader n n.size s).read w with
  | none => exact ⟨by simp [out,payloadRoom],rfl⟩
  | some v => exact ⟨width_drawn ctx v.1,by nofun,rfl⟩

def draw := (process probe).seq ((Block.clear .arg).seq wake).draw

def drawPrice (n s : ℕ) (ctx : T) :=
  work probe (width (header n s ctx)) (probeCost n s) (limit n s) (payloadRoom n (width ctx)) +
    1 + (limit n s+2+1+1)

theorem draw_exec (n s : ℕ) (ctx : T) {w t : List Bool} {v : Option (FastEllipticBits.Triple n)}
    (h : tripleInput n n.size s w=some (v,t)) :
    ∃ u, w=u++t ∧ draw.Exec (TreeIO.state (before n s ctx) true)
      (TreeIO.state (drawn ctx v) true) u (drawPrice n s ctx) := by
  rw [← triple_agrees] at h
  obtain ⟨u,e,hit,_⟩ := Observe.trace h
  have f : Observe.Parses (tripleReader n n.size s) probeBody (header n s ctx) (probeCost n s) := by
    intro l
    refine ⟨_,probe_call n s ctx l,?_⟩
    cases (tripleReader n n.size s).read l <;> simp [out,drawn]
  have lim : u.length≤limit n s := Observe.limit f hit
  obtain ⟨y,rfl,res⟩ := Private.Observe.run (ready n s ctx) hit lim
  have clear := Block.clear_exec (m:=ScanReader.state u (drawn ctx v) false)
    (s:=TreeIO.state (drawn ctx v) false) (a:=bits u.reverse) Port.arg rfl rfl
    (by intro i ne;cases i <;> first | rfl | cases (ne rfl))
  have z := res.seq (clear.seq (wake_exec _)).draw
  rw [List.append_nil] at z
  exact ⟨u,e,z.mono (by unfold drawPrice; simp only [bits,List.length_map,List.length_reverse];omega)⟩

end BitTape.Elliptic
#print axioms BitTape.Elliptic.draw_exec
