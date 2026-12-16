module

public import BitYLocalDigit
public import BitYLocalRec

@[expose] public section

/-! Accounting for the varying width of the partial lift. Starting
with any residue representative, one digit at a time maintains
a representative below the current prime power. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Hensel
open KalaiHenselRoot (digit step lift)
open BitYArithmetic (size_add size_mul)
variable [Fact p.Prime] {r : ℕ}

noncomputable def code := YPrograms.code.KalaiHenselRoot.lift
noncomputable def worker := YPrograms.code.KalaiHenselRoot.lift._f
noncomputable def body := (T.right^[5]) worker
noncomputable def hi :=
  (((stepCode.app (index 8)).app ((addCode.app (index 3)).app (num 1).literal)).app
    (index 2)).app (((Rec.prev (index 0)).app (index 2)).app (index 1))

noncomputable def fn (e : T) := T.pair (curry 3 body) e
noncomputable def state (e : T) (n : ℕ) (u : T) (D : ℤ) (r : ℕ) :=
  put [num n,u,integer D,integer r] (curry 4 body) e
noncomputable def more (e : T) (n : ℕ) (u : T) (D : ℤ) (r : ℕ) :=
  put [num n,integer D,integer r,u] (curry 4 hi) (state e (n+1) u D r)

def Visit (g : T) (D : ℤ) (r : ℕ) (out : ℤ) (K : ℕ) :=
  ∃ a b i j k, Call g .nil a i ∧ Call a (integer D) b j ∧ Call b (integer r) (integer out) k ∧
    i+j+k ≤ K

theorem low (ρ η : T) (D : ℤ) (r : ℕ) :
    Visit (delay smaller (num 0) (fn ρ) η) D r r 400 := by
  have a := within_eval% body at (state ρ 0 .nil D r) using []
  have v := head (BitYDelayCost.stop smaller (fn ρ) η)
    (Call.body Within.lam) (Call.body Within.lam)
  exact ⟨_,_,_,_,_,v,Call.body .lam,Call.body a,by omega⟩

theorem high {out : ℤ} (h : Within hi (more ρ n (delay smaller (num n) (fn ρ) η) D r)
    (integer out) i) :
    Visit (delay smaller (num (n+1)) (fn ρ) η) D r out (i+30*(n+1).size+500) := by
  let u := delay smaller (num n) (fn ρ) η
  have a := within_eval% body at (state ρ (n+1) u D r) using [h,@BitYReaders.successor]
  have v := head (BitYDelayCost.number n (fn ρ) η)
    (Call.body Within.lam) (Call.body Within.lam)
  exact ⟨_,_,_,_,_,v,Call.body .lam,Call.body a,by omega⟩

theorem Visit.mono {out : ℤ} (h : Visit g D r out K) (l : K ≤ H) : Visit g D r out H := by
  obtain ⟨_,_,_,_,_,a,b,d,s⟩ := h
  exact ⟨_,_,_,_,_,a,b,d,by omega⟩

theorem Visit.prev {out : ℤ} (h : Visit g D r out K)
    (s : Within x ρ g i) (d : Within y ρ (integer D) j) (v : Within z ρ (integer r) k) :
    Within (((Rec.prev x).app y).app z) ρ (integer out) (i+j+k+K+15) := by
  obtain ⟨_,_,_,_,_,a,b,c,le⟩ := h
  have start := Within.app Within.lam s (a.run .arg .literal)
  exact (c.run (b.run start d) v).mono (by omega)

def tick (W : ℕ) := 18*unitCost W+3000
def cost (W n : ℕ) := n*tick W+400
def fee (W : ℕ) := cost W W+200

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) := by
  have c := Rate.c (X:=X)
  exact ((h.left (((c 18).left (unit_rate h)).add (c 3000))).add (c 400)).add (c 200)

theorem digit_below (h : r < p^e) (D : ℤ) :
    ∃ t : ℕ, step p e D r = t ∧ t < p^(e+1) := by
  let a := (digit p e D r).val
  refine ⟨r+p^e*a,by unfold step; push_cast; rfl,?_⟩
  have l : a+1 ≤ p := (digit p e D r).val_lt
  have q := Nat.mul_le_mul_left (p^e) l
  rw [pow_succ]
  rw [Nat.mul_succ] at q
  omega

theorem loop (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) (hr : r < p) (ctx : Spot ρ 0 (num p)) (η : T) :
    ∃ t : ℕ, t < p^(n+1) ∧ Visit (delay smaller (num n) (fn ρ) η) D r t (cost W n) := by
  induction n with
  | zero => exact ⟨r,by simpa using hr,by simpa [cost] using low ρ η D r⟩
  | succ n ih =>
    have pw := subpower (Fact.out : p.Prime) hpw (show n+1 ≤ n+1+1 by omega)
    obtain ⟨a,ha,h⟩ := ih (by omega) pw
    let u := delay smaller (num n) (fn ρ) η
    let e := more ρ n u D r
    have g := idx 0 u (env:=e) rfl
    have v := idx 1 (integer r) (env:=e) rfl
    have d := idx 2 (integer D) (env:=e) rfl
    have c := idx 3 (num n) (env:=e) rfl
    have b := idx 8 (num p) (env:=e) ctx
    have add := nAdd (small (by omega : n≤W)) (oneSmall W) c Within.literal
    have z := step_run hp hn pw hd ((Nat.size_le_size ha.le).trans pw) b add d (h.prev g d v)
    obtain ⟨t,eq,ht⟩ := digit_below ha D
    rw [eq] at z
    exact ⟨t,ht,(high z).mono (by
      have := small hn
      have := unit_ge W
      unfold cost; rw [Nat.succ_mul n (tick W)]; unfold tick; omega)⟩

theorem run (hp : p.size ≤ W) (hn : n ≤ W) (hpw : (p^(n+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) (hr : r < p)
    {x y z v ρ : T} {i j k l : ℕ}
    (a : Within x ρ (num p) i) (b : Within y ρ (num n) j)
    (d : Within z ρ (integer D) k) (w : Within v ρ (integer r) l) :
    ∃ t : ℕ, t < p^(n+1) ∧
      Within ((((code.app x).app y).app z).app v) ρ (integer t) (i+j+k+l+fee W) := by
  let e := put [num p,num n,integer D,integer r] code ρ
  let f := push (num p) worker.right e
  obtain ⟨t,h,_,_,_,_,_,c0,c1,c2,ll⟩ := loop (ρ:=f) hp hn hpw hd hr rfl (closure smaller (num n) e)
  have st : Within (worker.app (index 3)) e (fn f) 14 :=
    (Within.app .lam (idx 3 (num p) (env:=e) rfl) .lam).mono (by decide)
  have a0 := enter c0 (idx 2 (num n) (env:=e) rfl) st
  have a1 := c1.run a0 (idx 1 (integer D) (env:=e) rfl)
  have a2 := c2.run a1 (idx 0 (integer r) (env:=e) rfl)
  have u := Nat.mul_le_mul_right (tick W) hn
  exact ⟨t,h,(Within.app (.app (.app (.app .lam a .lam) b .lam) d .lam) w a2).mono
    (by unfold fee cost; unfold cost at ll; omega)⟩

end Hensel
end BitYLocal
#print axioms BitYLocal.Hensel.run
