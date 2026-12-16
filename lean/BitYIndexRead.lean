module

public import BitYCarriedChoice
public import BitYPacketStep
public import BitYPrePrimitives

@[expose] public section

/-! The actual index reader for the local-root tables. Price the delayed natural case split,
including short reads and the value decoder on the actual suffix. -/
namespace BitYIndexRead
open BitXCode BitYCost
open BitYSeedBuild (put curry)
open BitXCode (index)
open BitYSparseCode (push idx)
open KalaiFactoredBits (readIndex IndexRead)

def record (o : IndexRead) :=
  T.pair (match o.value with | none=>.nil | some i=>.pair (num i) .nil)
    (.pair (.bits o.remaining) (.pair (num o.charged) .nil))
open BitYCoin (price output digits)
open KalaiExactCoin (value readWord Word)
open BitYPre (add_apply lt_apply)
open BitYDelayed (delay smaller)
open BitYDelayCost (head number enter closure)
open BitYMetadata (rootStep)
open BitYMetadata (rootFee clog_counted)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7800000
variable {t n k i j K : ℕ} {ρ v x r : T} {w b : List Bool}

noncomputable def body := YPrograms.code.KalaiFactoredBits.readIndex._f.right.right.right.right
noncomputable def ok := body.right.left.right.right.right.right.right
noncomputable def matchR := ok.right.left.right
noncomputable def onWord := matchR.right.right.right.right
noncomputable def attempt := onWord.right.left.right
noncomputable def step (t : ℕ) (ρ : T) := put [num t] (curry 4 body) ρ
noncomputable def state (e : T) (n : ℕ) (r : T) (w : List Bool) :=
  push (.bits w) body (push r body.lam (push (num n) body.lam.lam e))
noncomputable def branch (e : T) (n : ℕ) (r : T) (w : List Bool) :=
  push r ok (push (.bits w) ok.lam (push (num n) ok.lam.lam (state e (n+1) r w)))
noncomputable def decoded (e : T) (n : ℕ) (r : T) (w : List Bool) (k : ℕ) :=
  push (num k) matchR (branch e n r w)
noncomputable def wordEnv (e : T) (k : ℕ) (a : Word k) (b : List Bool) :=
  push (.bits b) onWord (push (digits k a) onWord.lam e)

theorem worker_eq : YPrograms.code.KalaiFactoredBits.readIndex._f = curry 4 body := rfl

theorem end_run (e r : T) (w : List Bool) :
    Within body (state e 0 r w) (record ⟨none,w,0⟩) 400 := by
  have a := within_eval% body at (state e 0 r w) using []
  exact a.mono (by decide)

theorem more {e : T} (h : Within ok (branch e n r w) v j) :
    Within body (state e (n+1) r w) v (15*(n+1).size+j+400) := by
  have a := within_eval% body at (state e (n+1) r w) using [h,@BitYReaders.successor]
  exact a.mono (by omega)

theorem openWord (h : Within matchR (decoded (step t ρ) n r w (Nat.clog 2 t)) v j) :
    Within ok (branch (step t ρ) n r w) v (j+rootFee t.size+30*t.size+100) := by
  have a := idx 6 (num t) (env:=branch (step t ρ) n r w) rfl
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

noncomputable def checkEnv (t : ℕ) (ρ : T) (n : ℕ) (r : T) (w : List Bool)
    (k : ℕ) (u : Word k) (b : List Bool) :=
  push (num (value k u)) attempt (wordEnv (decoded (step t ρ) n r w k) k u b)

def again :=
  (((index 0).fst.lam.app (index 0)).mk (((index 0).snd.fst.lam.app (index 0)).mk
    (((addCode.app ((index 0).snd.snd.fst.lam.app (index 0))).app (index 4)).mk T.nil.literal)))

def stop := ((T.arg.mk T.nil.literal).lam.app (index 0)).mk ((index 1).mk ((index 3).mk T.nil.literal))

theorem shape : attempt =
    T.branch ((ltCode.app (index 0)).app (index 10))
      (again.lam.app (((T.arg.app T.nil.literal).lam.app (index 4)).app (index 1))) stop := rfl

def append (o : IndexRead) (k : ℕ) : IndexRead := ⟨o.value,o.remaining,o.charged+k⟩

theorem add (o : IndexRead)
    (h : Within (index 4) (push (record o) again ρ) (num k) 10) :
    Within again (push (record o) again ρ) (record (append o k))
      (15*o.charged.size+64*k.size+100) := by
  let e := push (record o) again ρ
  have y := idx 0 (record o) (env:=e) rfl
  have count := add_apply (Within.app .lam y Within.arg.right.right.left) h
  exact (Within.mk (Within.app .lam y Within.arg.left)
    ((Within.app .lam y Within.arg.right.left).mk (count.mk .literal))).mono (by omega)

def answer (t a k : ℕ) (b : List Bool) (o : IndexRead) : IndexRead :=
  if a<t then ⟨some a,b,k⟩ else append o k

theorem run (u : Word k) (o : IndexRead)
    (hd : Call r .nil v i) (next : Call v (.bits b) (record o) j) (t n : ℕ) (w : List Bool) (ρ : T) :
    Within attempt (checkEnv t ρ n r w k u b) (record (answer t (value k u) k b o))
      (i+j+15*o.charged.size+64*k.size+15*k+38*t.size+400) := by
  let e := checkEnv t ρ n r w k u b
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
    exact (cmp.yes ((Within.app .lam d (Within.arg.mk .literal)).mk
      (tail.mk (width.mk .literal)))).mono (by omega)
  · rw [answer,ite_eq_right lt]
    rw [decide_eq_false lt] at cmp
    have tab := idx 4 r (env:=e) rfl
    have t := next.run (Within.app .lam tab (hd.run Within.arg .literal)) tail
    have cost := add o (idx 4 (num k) (env:=push (record o) again e) rfl)
    exact (cmp.no (Within.app .lam t cost)).mono (by omega)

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

variable {W B : ℕ}

theorem blocks (ht : t.size ≤ W) (ρ cap : T) (n : ℕ) (hb : n≤B) (w : List Bool) :
    Call (ready (step t ρ) cap n) (.bits w) (record (readIndex t n w)) (n*unitFee W B+400) := by
  induction n generalizing w with
  | zero =>
    rw [readIndex]
    exact (Call.body (end_run (step t ρ) .nil w)).mono (by omega)
  | succ n ih =>
    let e := step t ρ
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
    rw [Nat.succ_mul,readIndex]
    cases h : readWord (Nat.clog 2 t) w with
    | none =>
      have q := short (e:=e) (n:=n) (r:=r) h
      exact (Call.body (more (openWord q))).mono (by unfold unitFee; simp only [k] at cost1 ck sk; omega)
    | some u =>
      obtain ⟨a,b⟩ := u
      have cont := ih (by omega) b
      let out := readIndex t n b
      have charge : out.charged ≤ B*W :=
        (KalaiFactoredBits.readIndex_charge t n b).2.trans (Nat.mul_le_mul (by omega) ck)
      have so := BitYPre.size_self out.charged
      have z := run a out (load e cap n) cont t n w ρ
      have g := got (r:=r) (n:=n) (e:=e) h z
      have o := Call.body (more (openWord g))
      change Call _ _ (record (answer t (value k a) k b out)) _
      exact o.mono (by unfold unitFee; simp only [k] at cost1 ck sk; omega)

def fee (W B : ℕ) := B*unitFee W B + 15*B + 550

noncomputable def reader := YPrograms.code.KalaiFactoredBits.readIndex
noncomputable def execBody := reader.right.right.right
noncomputable def execEnv (t b : ℕ) (w : List Bool) (ρ : T) :=
  put [num t,num b,.bits w] (curry 3 execBody) ρ

theorem counted (ht : t.size ≤ W) (b : ℕ) (w : List Bool) (ρ : T) :
    Within execBody (execEnv t b w ρ) (record (readIndex t b w)) (fee W b) := by
  let q := execEnv t b w ρ
  let e := step t q
  have a := idx 1 (num b) (env:=q) rfl
  have f : Within (YPrograms.code.KalaiFactoredBits.readIndex._f.app (index 2))
      q (handler e) 30 := by
    rw [worker_eq]
    exact (Within.app .lam
      (idx 2 (num t) (env:=q) rfl) .lam).mono (by decide)
  have r : Within ((((BitYDelayed.call smaller).lam.lam.app (index 1)).app
      (YPrograms.code.KalaiFactoredBits.readIndex._f.app (index 2)))) q
      (ready e (closure smaller (num b) q) b) (15*b.size+100) := by
    cases b with
    | zero =>
      exact (enter a f (BitYDelayCost.stop smaller _ _) (Call.body .lam) (Call.body .lam)).mono (by omega)
    | succ n =>
      exact (enter a f (number n _ _) (Call.body .lam) (Call.body .lam)).mono (by omega)
  have l := BitYPre.size_self b
  exact ((blocks ht q _ b le_rfl w).run r (idx 0 (.bits w) (env:=q) rfl)).mono (by unfold fee; omega)
end
end BitYIndexRead
#print axioms BitYIndexRead.counted
