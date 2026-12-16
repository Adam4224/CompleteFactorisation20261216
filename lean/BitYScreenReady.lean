module

public import BitYScreenAny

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
open BitYPre (indexed eq_apply)
open BitPrivateBandTest (ready)
open SmallPart (value)

def readyBody := T.branch ((eqCode.app T.arg.snd.fst).app (num 1).literal)
  T.nil.literal ((T.mk (.literal allT) (index 1)).app T.arg.fst)
def readyCode := lamN 3 readyBody
def readyFee (w : ℕ) := w*(anyCost w+20)+250

theorem value_eq (s : State a) : value s.factors=a ↔ s.remaining=1 := by
  constructor
  · intro h
    have e := s.product
    rw [h] at e
    exact Nat.eq_of_mul_eq_mul_left (limits s).1 (by simpa using e)
  · intro h
    simpa only [h,mul_one] using s.product

def readyEnv (a N : ℕ) (t ρ : T) := frameN readyBody [num a,num N,t] ρ

theorem checked (N : ℕ) (s : State a) (hs : StateR a s t)
    (hn : N.size≤w) (ha : a.size≤w) (ρ : T) :
    Within readyBody (readyEnv a N t ρ) (.bit (ready N s)) (readyFee w) := by
  let e := readyEnv a N t ρ
  have arg : Within T.arg.fst e (factorsTree s.factors) 3 := by rw [←factors_eq hs.1]; exact Within.arg.fst
  have p : Within T.arg.snd.fst e (num s.remaining) 4 := by
    rw [← show t.right.left=num s.remaining from hs.2.1]
    exact Within.arg.snd.fst
  have eq := eq_apply p (Within.literal (y:=num 1))
  rw [show Nat.size 1=1 by decide] at eq
  have l := (limits s).2.1.trans ha
  have run := all_run (fs:=s.factors) hn (fun z hz=>(factors_width s z hz).trans ha)
  have ns := indexed 1 (x:=num N) (ρ:=e) rfl
  have cost := Nat.mul_le_mul_right (anyCost w+20) l
  unfold ready
  rw [show decide (value s.factors=a)=decide (s.remaining=1) from decide_eq_decide.mpr (value_eq s)]
  cases e : decide (s.remaining=1) with
  | false =>
    rw [e] at eq
    exact (eq.no .literal).mono (by unfold readyFee; omega)
  | true =>
    rw [e] at eq
    exact (eq.yes (.app (.mk .literal ns) arg run)).mono (by unfold readyFee; omega)

abbrev ReadyRule : Rel (∀ {a : ℕ}, ℕ → State a → Bool) :=
  Arrow RN (fun a=>Arrow RN (fun _=>Arrow (StateR a) (fun _=>RB)))

theorem ready_rule (ρ : T) : Realizes ReadyRule (@ready) readyCode ρ := by
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  intro s t hs
  exact ⟨_,(checked N s hs (le_max_left _ _) (le_max_right _ _) ρ).value,rfl⟩
end BitYScreen
#print axioms BitYScreen.ready_rule
