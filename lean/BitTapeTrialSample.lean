module

public import BitTapeTrialHeader
public import BitTapeEllipticRound

@[expose] public section

/-! Observe a rank in a finite strip using precisely the prefix read
by rankInput, then expose just the rank and the original context. -/
noncomputable section
namespace BitTape.Trial
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitYSource.Point (Params Task)
open BitYSource
open BitYSource.Rank (Request)
open MainInternalRequestLoop (Word Atom)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open FifthPrintedGateWiring (Report)
open TreeIO (state width)
open LateInternalGatePrices (genus)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 70000
variable {N M d : ℕ} {r : Request N} {l : Bool} {ctx : T}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {bits t : List Bool}

namespace Sample
open BitYPublic.Floor.Strip (tree size)
open BitTape.Pair (Port)
open TreeIO (frame tape)
open BitPrivateBudgetedRank (Strip)
open BitPrivateRankInput (rankInput)
open BitTape.Private.Observe (Ready work process)
open Elliptic (wake wake_exec)
variable {s : Strip} {i : ℕ}

def reader (s : Strip) := FairCursorLaw.mapped (SmallFactorFairBlocks.digit (Rank.width s)) Fin.val

theorem reads (s : Strip) : (reader s).read=rankInput s.q s.M s.V s.Q s.r s.slope := by
  rw [reader,SmallFactorStreamedTrials.read_map,SmallFactorStreamedTrials.digit_agrees]
  rfl

def probeBody :=
  let drawn := Rank.draw (.fst (.snd (.fst .arg))) (.snd .arg)
  T.branch drawn (.literal .nil) (.mk (.fst (.fst drawn)) (.fst .arg))
def probe := T.pair probeBody .nil
def fee (m : ℕ) := 2*(m+2)^Classical.choose Rank.draw_small+40
def quota (m : ℕ) := 10*fee m+1
def maxBits (m : ℕ) := (m+2)^Classical.choose Rank.width_small
def out (h : T) : Option (ℕ×List Bool)→T
  | none=>.nil
  | some (v,_)=>.pair (num v) h
def cap (m : ℕ) := 4*maxBits m+1+m+1

theorem test (r : Request N) (ctx : T) (h : r.sized M) (w : List Bool) :
    Within probeBody (frame probeBody (.pair (Trial.request ctx r) (.bits w)) .nil)
      (out (Trial.request ctx r) ((reader r.s).read w)) (fee M) := by
  rw [reads]
  let ρ := frame probeBody (.pair (Trial.request ctx r) (.bits w)) .nil
  have a : Within .arg ρ (.pair (Trial.request ctx r) (.bits w)) 2 := Within.arg
  have ev := Rank.draw_run (s:=r.s) a.left.right.left a.right
  have small := (Classical.choose_spec Rank.draw_small r.s).trans
    (Nat.pow_le_pow_left (show size r.s+2≤M+2 by have := h.1;omega) _)
  cases eq : rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope w with
  | none => rw [eq] at ev;exact (ev.no Within.literal).mono (by unfold fee;omega)
  | some v =>
    rcases v with ⟨v,t⟩
    rw [eq] at ev
    exact (ev.yes (ev.left.left.mk a.left)).mono (by unfold fee;omega)

theorem width_le (h : r.sized M) : Rank.width r.s ≤ maxBits M :=
  (Classical.choose_spec Rank.width_small _).trans
    (Nat.pow_le_pow_left (by have := h.1;omega) _)

theorem ready (r : Request N) (ctx : T) (h : r.sized M) (le : width (Trial.request ctx r)≤M) :
    Ready (reader r.s) probe (Trial.request ctx r) (fee M) (quota M) (cap M)
      (fun v y=>y=.pair (num v) (Trial.request ctx r)) := by
  intro w _
  refine ⟨_,Call.body (test r ctx h w),?_⟩
  cases eq : (reader r.s).read w with
  | none => exact ⟨by simp only [out,cap,TreeIO.nil_width];omega,rfl⟩
  | some v =>
    obtain ⟨v,u⟩ := v
    rw [reads] at eq
    have a := (Rank.drawn (s:=r.s) eq).trans (width_le h)
    have := Genus.width_num v
    exact ⟨by simp only [out,cap,TreeIO.pair_width];omega,by nofun,rfl⟩

def push (b : Bool) : Block Port := Order.Control.one fun _ => fun
  | .x => .push (.bit b)
  | _ => .stay
def beginBlock := ((push true).seq (push false)).draw
def sample := (process probe).seq ((Block.clear .arg).seq wake).draw
def block := beginBlock.seq sample

theorem begin_exec (x : T) :
    beginBlock.Exec (state x true) (ScanReader.waiting x []) [] 3 := by
  let m := Pair.setup (Cell.bit true::tape x) [] [] (Compact.bin 1)
  have a : (push true).Exec (state x true) m 1 := by
    apply Order.Control.exec;intro i;cases i <;> rfl
  have b : (push false).Exec m (ScanReader.waiting x []) 1 := by
    apply Order.Control.exec;intro i;cases i <;> rfl
  exact (a.seq b).draw

def charge (m z : ℕ) := 3+1+(work probe z (fee m) (quota m) (cap m) + 1 + (quota m+2+1+1))

theorem run (h : r.sized M) (le : width (Trial.request ctx r)≤M)
    (hit : rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope bits=some (i,t)) :
    ∃ a, bits=a++t ∧ block.Exec (state (Trial.request ctx r) true)
      (state (.pair (num i) (Trial.request ctx r)) true) a (charge M (width (Trial.request ctx r))) := by
  rw [←reads] at hit
  obtain ⟨u,e,got,_⟩ := Observe.trace hit
  have f : Observe.Parses (reader r.s) probeBody (Trial.request ctx r) (fee M) := by
    intro l
    refine ⟨_,test r ctx h l,?_⟩
    cases (reader r.s).read l <;> simp [out]
  have lim : u.length≤quota M := Observe.limit f got
  obtain ⟨y,rfl,res⟩ := Private.Observe.run (ready r ctx h le) got lim
  let z := T.pair (num i) (Trial.request ctx r)
  have clear := Block.clear_exec (m:=ScanReader.state u z false)
    (s:=state z false) (a:=BitTape.bits u.reverse) Port.arg rfl rfl
    (by intro j ne;cases j <;> first | rfl | cases (ne rfl))
  have ex := (begin_exec _).seq (res.seq (clear.seq (wake_exec _)).draw)
  rw [List.append_nil,List.nil_append] at ex
  exact ⟨u,e,ex.mono (by unfold charge; simp only [BitTape.bits,List.length_map,List.length_reverse];omega)⟩

theorem charge_small {S : Type} {w f g : S → ℕ}
    (m : Small w f) (z : Small w g) : Small w (fun s=>charge (f s) (g s)) := by
  have c := Small.const (w:=w)
  have a := m.add (c 2)
  have b := ((c 2).mul (a.pow (Classical.choose Rank.draw_small))).add (c 40)
  have l := ((c 10).mul b).add (c 1)
  have y := ((((c 4).mul (a.pow (Classical.choose Rank.width_small))).add (c 1)).add m).add (c 1)
  have d := (((((c 80).mul ((((c 4).mul l).add z).add (c 2))).add
    ((c 40).mul y)).add b).add ((c 24).mul l)).add (c 130)
  have q := Elliptic.cubic_small (Private.Observe.code probe) d
  have p := (q.add (c 1)).add ((l.mul (q.add (c 9))).add (c 1))
  exact (c (3+1)).add ((p.add (c 1)).add (((l.add (c 2)).add (c 1)).add (c 1)))

end Sample
end BitTape.Trial
#print axioms BitTape.Trial.Sample.run
