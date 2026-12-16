module

public import BitYExactTry

@[expose] public section

/-! Linear in the cap on blocks with a uniform polynomial cost per
block. The recursive call is made only on the post-read suffix. -/
namespace BitYExact
open BitXCode BitYCost BitYDelayed
open BitYSparseCode (idx push)
open BitXCode (index)
open BitYCarried (record execEnv execBody)
open BitYMetadata (rootFee rootStep)
open BitYDelayCost (head enter number closure)
open KalaiExactCoin (execute Execution value readWord Word)
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 5800000

noncomputable def handler (e : T) := T.pair body.lam.lam e
noncomputable def tab (e cap : T) (n : ℕ) := delay smaller (num n) (handler e) cap
noncomputable def arg (e cap : T) : ℕ → T
  | 0 => .nil
  | n+1 => tab e cap n
noncomputable def ready (e cap : T) (n : ℕ) :=
  T.pair body (push (arg e cap n) body.lam (push (num n) body.lam.lam e))

theorem load (e cap : T) (n : ℕ) :
    Call (tab e cap n) .nil (ready e cap n) (15*n.size+50) := by
  cases n with
  | zero =>
    exact (head (BitYDelayCost.stop smaller (handler e) cap)
      (Call.body .lam) (Call.body .lam)).mono (by omega)
  | succ n =>
    exact (head (number n (handler e) cap) (Call.body .lam) (Call.body .lam)).mono (by omega)

def unitFee (W B : ℕ) :=
  BitYCoin.price W + rootFee W + 300*W + 100*B + 20*(B*W) + 3000

variable {s t n W B : ℕ}

theorem blocks (hs : s.size ≤ W) (ht : t.size ≤ W) (ρ cap : T) (n : ℕ) (hb : n≤B) (w : List Bool) :
    Call (ready (step s t ρ) cap n) (.bits w) (record (execute s t n w)) (n*unitFee W B+400) := by
  induction n generalizing w with
  | zero =>
    rw [execute]
    exact (Call.body (end_run (step s t ρ) .nil w)).mono (by omega)
  | succ n ih =>
    let e := step s t ρ
    let r := tab e cap n
    let k := Nat.clog 2 t
    have ck : k≤W :=
      ((Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr (Nat.lt_size_self t).le).trans ht
    have cost1 : BitYCoin.price k ≤ BitYCoin.price W := by
      unfold BitYCoin.price
      have size := Nat.size_le_size ck
      gcongr
    have cost2 : rootFee t.size ≤ rootFee W := by unfold rootFee rootStep; gcongr
    have sn := BitYPre.size_self (n+1)
    have sp := BitYPre.size_self n
    have sk := BitYPre.size_self k
    rw [Nat.succ_mul,execute]
    cases h : readWord (Nat.clog 2 t) w with
    | none =>
      have q := short (e:=e) (n:=n) (r:=r) h
      exact (Call.body (more (openWord q))).mono (by unfold unitFee; simp only [k] at cost1 ck sk; omega)
    | some u =>
      obtain ⟨a,b⟩ := u
      have cont := ih (by omega) b
      let out := execute s t n b
      have charge : out.charged ≤ B*W :=
        (KalaiExactCoin.execute_charge s t n b).2.trans (Nat.mul_le_mul (by omega) ck)
      have so := BitYPre.size_self out.charged
      have z := run a out (load e cap n) cont s t n w ρ
      have g := got (r:=r) (n:=n) (e:=e) h z
      have o := Call.body (more (openWord g))
      change Call _ _ (record (answer s t (value k a) k b out)) _
      exact o.mono (by unfold unitFee; simp only [k] at cost1 ck sk; omega)

def fee (W B : ℕ) := B*unitFee W B + 15*B + 550

theorem counted (hs : s.size ≤ W) (ht : t.size ≤ W) (b : ℕ) (w : List Bool) (ρ : T) :
    Within execBody (execEnv s t b w ρ) (record (execute s t b w)) (fee W b) := by
  let q := execEnv s t b w ρ
  let e := step s t q
  have a := idx 1 (num b) (env:=q) rfl
  have f : Within ((YPrograms.code.KalaiExactCoin.execute._f.app (index 3)).app (index 2))
      q (handler e) 30 := by
    rw [worker_eq]
    exact (Within.app (.app .lam (idx 3 (num s) (env:=q) rfl) .lam)
      (idx 2 (num t) (env:=q) rfl) .lam).mono (by decide)
  have r : Within ((((BitYDelayed.call smaller).lam.lam.app (index 1)).app
      ((YPrograms.code.KalaiExactCoin.execute._f.app (index 3)).app (index 2)))) q
      (ready e (closure smaller (num b) q) b) (15*b.size+100) := by
    cases b with
    | zero =>
      exact (enter a f (BitYDelayCost.stop smaller _ _) (Call.body .lam) (Call.body .lam)).mono (by omega)
    | succ n =>
      exact (enter a f (number n _ _) (Call.body .lam) (Call.body .lam)).mono (by omega)
  have l := BitYPre.size_self b
  exact ((blocks hs ht q _ b le_rfl w).run r (idx 0 (.bits w) (env:=q) rfl)).mono (by unfold fee; omega)
end
end BitYExact
#print axioms BitYExact.counted
