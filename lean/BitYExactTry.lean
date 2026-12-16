module

public import BitYExactStep

@[expose] public section

/-! A rejected block forces one predecessor on the returned suffix.
Its output charge is incremented by precisely the block width. -/
namespace BitYExact
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYCarried (record)
open BitYPre (add_apply lt_apply succ_apply le_apply)
open KalaiExactCoin (execute Execution value readWord Word)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 4900000
variable {s t n k i j K a : ℕ} {ρ v x r : T} {w b : List Bool}

noncomputable def checkEnv (s t : ℕ) (ρ : T) (n : ℕ) (r : T) (w : List Bool)
    (k : ℕ) (u : Word k) (b : List Bool) :=
  push (num (value k u)) attempt (wordEnv (decoded (step s t ρ) n r w k) k u b)

def again :=
  (((index 0).fst.lam.app (index 0)).mk (((index 0).snd.fst.lam.app (index 0)).mk
    (((addCode.app ((index 0).snd.snd.fst.lam.app (index 0))).app (index 4)).mk T.nil.literal)))

def stop :=
  (((T.arg.mk T.nil.literal).lam.app ((leCode.app (succCode.app (index 0))).app
    (index 11))).mk ((index 1).mk ((index 3).mk T.nil.literal)))

theorem shape : attempt =
    T.branch ((ltCode.app (index 0)).app (index 10))
      (again.lam.app (((T.arg.app T.nil.literal).lam.app (index 4)).app (index 1))) stop := rfl

def append (o : Execution) (k : ℕ) : Execution := ⟨o.value,o.remaining,o.charged+k⟩

theorem add (o : Execution)
    (h : Within (index 4) (push (record o) again ρ) (num k) 10) :
    Within again (push (record o) again ρ) (record (append o k))
      (15*o.charged.size+64*k.size+100) := by
  let e := push (record o) again ρ
  have y := idx 0 (record o) (env:=e) rfl
  have count := add_apply (Within.app .lam y Within.arg.right.right.left) h
  exact (Within.mk (Within.app .lam y Within.arg.left)
    ((Within.app .lam y Within.arg.right.left).mk (count.mk .literal))).mono (by omega)

def answer (s t a k : ℕ) (b : List Bool) (o : Execution) : Execution :=
  if a<t then ⟨some (decide (a<s)),b,k⟩ else append o k

theorem run (u : Word k) (o : Execution)
    (hd : Call r .nil v i) (next : Call v (.bits b) (record o) j) (s t n : ℕ) (w : List Bool) (ρ : T) :
    Within attempt (checkEnv s t ρ n r w k u b) (record (answer s t (value k u) k b o))
      (i+j+15*o.charged.size+64*k.size+15*k+38*s.size+38*t.size+400) := by
  let e := checkEnv s t ρ n r w k u b
  let a := value k u
  have d := idx 0 (num a) (env:=e) rfl
  have tail := idx 1 (.bits b) (env:=e) rfl
  have width := idx 3 (num k) (env:=e) rfl
  have cmp := lt_apply d (idx 10 (num t) (env:=e) rfl)
  have m := min_le_right a.size t.size
  rw [shape]
  by_cases lt : a<t
  · rw [answer,ite_eq_left lt]
    rw [decide_eq_true lt] at cmp
    have p := le_apply (succ_apply d) (idx 11 (num s) (env:=e) rfl)
    have h := min_le_right (a+1).size s.size
    have size : a.size ≤ k := Nat.size_le.mpr (KalaiExactCoin.value_lt k u)
    rw [show decide (a+1 ≤ s) = decide (a<s) from rfl] at p
    exact (cmp.yes ((Within.app .lam p (Within.arg.mk .literal)).mk
      (tail.mk (width.mk .literal)))).mono (by omega)
  · rw [answer,ite_eq_right lt]
    rw [decide_eq_false lt] at cmp
    have tab := idx 4 r (env:=e) rfl
    have t := next.run (Within.app .lam tab (hd.run Within.arg .literal)) tail
    have cost := add o (idx 4 (num k) (env:=push (record o) again e) rfl)
    exact (cmp.no (Within.app .lam t cost)).mono (by omega)
end
end BitYExact
#print axioms BitYExact.run
