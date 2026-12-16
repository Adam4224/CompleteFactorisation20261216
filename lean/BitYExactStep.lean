module

public import BitYCarriedChoice
public import BitYPacketStep
public import BitYPrePrimitives

@[expose] public section

/-! Fixed-block exact coin. Price the delayed natural case split,
including short reads and the value decoder on the actual suffix. -/
namespace BitYExact
open BitXCode BitYCost
open BitYSeedBuild (put curry)
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYCarried (record)
open BitYCoin (price output digits)
open KalaiExactCoin (execute Execution value readWord Word)
open BitYMetadata (rootFee clog_counted)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7800000
variable {s t n k i j K : ℕ} {ρ v x r : T} {w : List Bool}

noncomputable def body := YPrograms.code.KalaiExactCoin.execute._f.right.right.right.right.right
noncomputable def ok := body.right.left.right.right.right.right.right
noncomputable def matchR := ok.right.left.right
noncomputable def onWord := matchR.right.right.right.right
noncomputable def attempt := onWord.right.left.right
noncomputable def step (s t : ℕ) (ρ : T) := put [num s,num t] (curry 5 body) ρ
noncomputable def state (e : T) (n : ℕ) (r : T) (w : List Bool) :=
  push (.bits w) body (push r body.lam (push (num n) body.lam.lam e))
noncomputable def branch (e : T) (n : ℕ) (r : T) (w : List Bool) :=
  push r ok (push (.bits w) ok.lam (push (num n) ok.lam.lam (state e (n+1) r w)))
noncomputable def decoded (e : T) (n : ℕ) (r : T) (w : List Bool) (k : ℕ) :=
  push (num k) matchR (branch e n r w)
noncomputable def wordEnv (e : T) (k : ℕ) (a : Word k) (b : List Bool) :=
  push (.bits b) onWord (push (digits k a) onWord.lam e)

theorem worker_eq : YPrograms.code.KalaiExactCoin.execute._f = curry 5 body := rfl

theorem end_run (e r : T) (w : List Bool) :
    Within body (state e 0 r w) (record ⟨none,w,0⟩) 400 := by
  have a := within_eval% body at (state e 0 r w) using []
  exact a.mono (by decide)

theorem more {e : T} (h : Within ok (branch e n r w) v j) :
    Within body (state e (n+1) r w) v (15*(n+1).size+j+400) := by
  have a := within_eval% body at (state e (n+1) r w) using [h,@BitYReaders.successor]
  exact a.mono (by omega)

theorem openWord (h : Within matchR (decoded (step s t ρ) n r w (Nat.clog 2 t)) v j) :
    Within ok (branch (step s t ρ) n r w) v (j+rootFee t.size+30*t.size+100) := by
  have a := idx 6 (num t) (env:=branch (step s t ρ) n r w) rfl
  exact (Within.app .lam (clog_counted (Within.literal (y:=num 2)) a) h).mono (by omega)

theorem read (e : T) (k : ℕ) (a : Within (index 0) e (num k) 2)
    (b : Within (index 2) e (.bits w) 6) :
    Within ((YPrograms.code.KalaiExactCoin.readWord.app (index 0)).app (index 2)) e
      (output k (readWord k w)) (price k+21) :=
  (Within.app (.app .lam a .lam) b (BitYCoin.read_count k w _)).mono (by omega)

theorem short {e : T} (err : readWord k w=none) :
    Within matchR (decoded e n r w k) (record ⟨none,w,0⟩) (price k+500) := by
  let q := decoded e n r w k
  have u := read q k (idx 0 (num k) (env:=q) rfl) (idx 2 (.bits w) (env:=q) rfl)
  rw [err] at u
  have h := within_eval% matchR at q using [u]
  exact h.mono (by omega)

theorem got {e : T} {a : Word k} {b : List Bool} (yes : readWord k w=some (a,b))
    (h : Within attempt (push (num (value k a)) attempt (wordEnv (decoded e n r w k) k a b)) v j) :
    Within matchR (decoded e n r w k) v (j+price k+30*k+550) := by
  let q := decoded e n r w k
  let l := wordEnv q k a b
  have u := read q k (idx 0 (num k) (env:=q) rfl) (idx 2 (.bits w) (env:=q) rfl)
  rw [yes] at u
  have z := idx 2 (num k) (env:=l) rfl
  have d := idx 1 (digits k a) (env:=l) rfl
  have on : Within onWord l v (j+30*k+50) :=
    (Within.app .lam (Within.app (.app .lam z .lam) d (BitYCoin.decode_count k a _)) h).mono (by omega)
  have y := within_eval% matchR at q using [u,on]
  exact y.mono (by omega)
end
end BitYExact
#print axioms BitYExact.got
