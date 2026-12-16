module

public import BitYPrivateCounter
public import BitYPrePrimitives

@[expose] public section

/-! A private policy stores the launch and row limits and a closure
for the five visit counters. The closure captures just k and N. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYFeasible BitYPre
open MainPrivateScreenScan (Caps)
open BitPrivateInitializedSlot (caps counter)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def visitCounterBody : T :=
  .app (.lam (BitYSeed.body counter_fast.fast)) (.mk .outer .arg)

def visitCounter (k N : ℕ) : T := .pair visitCounterBody (.pair (num k) (num N))

def counterPrice (k N : ℕ) : ℕ := (k+N.size+2)^BitYSeed.exp counter_fast.fast+10

theorem visit_counter_call (k N : ℕ) (i : Fin 5) :
    Call (visitCounter k N) (num i.val) (num ((caps k N 0).visits i)) (counterPrice k N) := by
  let s : CounterArgs := ⟨k,N,⟨i.val,i.isLt.trans (by decide)⟩⟩
  apply Call.body
  refine (Within.app Within.lam (Within.mk Within.outer Within.arg) (BitYSeed.priced counter_fast.fast s _)).mono ?_
  unfold counterPrice
  dsimp only [s,CounterArgs.width]
  omega

theorem row_cap_fast : BitYSeed.Unary (fun cols => 2^Nat.clog 2 (8*cols)) :=
  ((bounded_clog2 ((Num.const 8).mul BitYSeed.natural)).power).fast

def capTree (k N columns : ℕ) : T :=
  .pair (visitCounter k N) (.pair (num (caps k N columns).launches) (.pair (num (caps k N columns).rows) .nil))

abbrev CapsR : Rel Caps := fun v => more (Arrow (RF 5) (fun _ => RN) v.visits)
  (more (RN v.launches) (more (RN v.rows) (fun _ => True)))

theorem caps_repr (k N columns : ℕ) : CapsR (caps k N columns) (capTree k N columns) := by
  refine ⟨?_,rfl,rfl,trivial⟩
  intro i _ hi
  cases hi
  exact ⟨_,(visit_counter_call k N i).value,rfl⟩

def capsBody : T :=
  let saved := T.mk (index 2) (index 1)
  let visits := T.mk (.literal visitCounterBody) saved
  let launch := T.app (.lam (BitYSeed.body counter_fast.fast)) (.mk saved (.literal (num 5)))
  let rows := T.app (BitYSeed.unary row_cap_fast) .arg
  .mk visits (.mk launch (.mk rows (.literal .nil)))

def capsCode : T := .lam (.lam (.lam capsBody))

def capsEnv (k N columns : ℕ) (ρ : T) : T :=
  .pair (num columns) (.pair capsBody (.pair (num N) (.pair (.lam capsBody)
    (.pair (num k) (.pair (.lam (.lam capsBody)) ρ)))))

def capsPrice (k N columns : ℕ) : ℕ :=
  counterPrice k N+(columns.size+2)^BitYSeed.exp row_cap_fast+55

theorem caps_body (k N columns : ℕ) (ρ : T) :
    Within capsBody (capsEnv k N columns ρ) (capTree k N columns) (capsPrice k N columns-6) := by
  let env := capsEnv k N columns ρ
  let launchArgs : CounterArgs := ⟨k,N,5⟩
  have save := Within.mk (indexed 2 (ρ := env) (x := num k) rfl) (indexed 1 (x := num N) rfl)
  have visits := Within.mk (Within.literal (y := visitCounterBody)) save
  have launch := Within.app Within.lam (Within.mk save (Within.literal (y := num 5)))
    (BitYSeed.priced counter_fast.fast launchArgs _)
  have rows := BitYSeed.unary_count row_cap_fast (Within.arg : Within .arg env (num columns) 2)
  refine (Within.mk visits (Within.mk launch (Within.mk rows Within.literal))).mono ?_
  unfold capsPrice counterPrice
  dsimp only [launchArgs,CounterArgs.width]
  omega

theorem caps_apply {K N C ρ : T} {k n columns a b c : ℕ}
    (hk : Within K ρ (num k) a) (hn : Within N ρ (num n) b) (hc : Within C ρ (num columns) c) :
    Within (.app (.app (.app capsCode K) N) C) ρ (capTree k n columns) (a+b+c+capsPrice k n columns) := by
  refine (Within.app (Within.app (Within.app Within.lam hk Within.lam) hn Within.lam) hc (caps_body k n columns ρ)).mono ?_
  unfold capsPrice
  omega

theorem caps_rule (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => CapsR) caps capsCode ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro columns _ rfl
  exact ⟨_,(caps_body k N columns ρ).value,caps_repr k N columns⟩

end BitYPrivate
