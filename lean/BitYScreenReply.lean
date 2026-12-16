module

public import BitYScreenCredit
public import BitYCertifiedScan
public import BitYScreenRate
public import BitYPreAdvance

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open BitYPre (indexed add_apply lt_apply le_apply)
open MainPrivateScreenScan (bumpVisit bumpLaunch zeroCounts)
open MainPrivateScreenReports (launchable)
open BitPrivateBandTest (ready passes)
variable {p : Plan} {c : Counts} {x y z l g r e cap : T} {P B K m n : ℕ}
def dropT (t : T) := T.pair (.tag 0) (.pair t .nil)
def stopT (t : T) := T.pair (.tag 1) (.pair t .nil)
def launchT (t u : T) := T.pair (.tag 2) (.pair t (.pair u (.pair .nil .nil)))

inductive Exit (p : Plan) (a n : ℕ) : T → ℕ → Prop where
  | stop (reason : T) : Exit p a n (stopT reason) 0
  | discard {c : Counts} {t : T} : Funded p c t → c.rows=n → Exit p a n (dropT t) (p.budget c)
  | launch {c : Counts} {t u : T} (s : State a) : Funded p c t → c.rows=n →
      StateR a s u → launchable p.N s → Exit p a n (launchT t u) (p.launch+p.budget c)

def answerT (y : T) (bits : List Bool) := T.pair (.pair y (.bits bits)) .nil

def Result (p : Plan) (a n : ℕ) (z : T) (B : ℕ) : Prop :=
  (z=.nil ∧ B=0) ∨ ∃ y bits, z=answerT y bits ∧ Exit p a n y B

def Paid (p : Plan) (a n : ℕ) (code env : T) (K : ℕ) :=
  ∃ z i B, Within code env z i ∧ Result p a n z B ∧ i+B≤K

theorem Paid.mono (h : Paid p a n x ρ K) (le : K≤P) : Paid p a n x ρ P := by
  obtain ⟨_,_,_,u,v,q⟩ := h
  exact ⟨_,_,_,u,v,q.trans le⟩

theorem equality {b : Bool} (h : Within x ρ (.bit b) K) :
    Within ((YPrograms.code.instDecidableEqBool.app x).app (T.bit true).literal) ρ
      (.bit b) (K+1+130) := by
  have q := BitYPre.bool_eq_counted h (Within.literal (y:=T.bit true))
  cases b <;> exact q

theorem bump_launch (h : Funded p c t) (u : Within x ρ t K) :
    Within (YPrograms.code.MainPrivateScreenScan.bumpLaunch.app x) ρ
      (lifted t c.launches) (K+15*p.digits+160) := by
  let e := T.pair t (.pair YPrograms.code.MainPrivateScreenScan.bumpLaunch.right ρ)
  have old : Within ((index 0).snd.fst.lam.app (index 0)) e (num c.launches) 8 := by
    rw [←h.launches]
    exact (Within.app .lam .arg Within.arg.snd.fst).mono (by decide)
  have inc := add_apply old (Within.literal (y:=num 1))
  have a : Within ((index 0).fst.lam.app (index 0)) e t.left 7 := .app .lam .arg Within.arg.fst
  have z : Within ((index 0).snd.snd.fst.lam.app (index 0)) e t.right.right.left 9 :=
    .app .lam .arg Within.arg.snd.snd.fst
  exact (Within.app .lam u (a.mk (inc.mk (z.mk .literal)))).mono
    (by rw [show Nat.size 1=1 by decide]; have := h.launch_width; omega)

theorem launch_cmp (h : Funded p c t) (u : Within x ρ t K) (v : Within y ρ p.cap P) :
    Within ((ltCode.app ((index 0).snd.fst.lam.app x)).app ((index 0).snd.fst.lam.app y)) ρ
      (.bit (decide (c.launches<p.caps.launches))) (K+P+38*p.digits+60) := by
  have old : Within ((index 0).snd.fst.lam.app x) ρ (num c.launches) (1+K+4+1) := by
    rw [←h.launches]
    exact .app .lam u Within.arg.snd.fst
  have hi : Within ((index 0).snd.fst.lam.app y) ρ (num p.caps.launches) (1+P+4+1) :=
    .app .lam v Within.arg.snd.fst
  exact (lt_apply old hi).mono (by have := h.launch_width; omega)
end BitYScreen
#print axioms BitYScreen.bump_launch
