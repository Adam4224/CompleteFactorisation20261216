module

public import BitYLocalFlatten

@[expose] public section

/-! For odd N, at most four roots are retained at each level.
A delayed recursive call computes each preceding level once. -/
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
variable {x y z a v s g u f t ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Two
open KalaiBinaryRoots (children roots mem_roots)
open BitYCarried (vec append_run previous binary_bound)
variable {xs : List ℕ} {r : ℕ}

noncomputable def code := YPrograms.code.KalaiBinaryRoots.roots
noncomputable def worker := YPrograms.code.KalaiBinaryRoots.roots._f
noncomputable def body := (T.right^[3]) worker
noncomputable def hi :=
  (Flatten.code.app ((Child.code.app (index 4)).app (index 1))).app
    ((T.arg.app T.nil.literal).lam.app (index 0))
noncomputable def fn (D : ℤ) (ρ : T) := T.pair body.lam (push (integer D) worker.right ρ)
noncomputable def state (D : ℤ) (ρ : T) (e : ℕ) (r : T) := put [integer D,num e,r] worker ρ
noncomputable def recur (D : ℤ) (ρ : T) (e : ℕ) (r : T) :=
  put [num e,r] hi.lam.lam (state D ρ (e+1) r)

def tick (W : ℕ) := 4*Child.fee W+unitCost W+4000
def cost (W e : ℕ) := e*tick W+400
def fee (W : ℕ) := cost W W+200
theorem fee_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) := by
  have c := Rate.c (X:=X)
  have t := ((c 4).left (Child.fee_rate hw)).add (unit_rate hw)
  exact ((hw.left (t.add (c 4000))).add (c 400)).add (c 200)

theorem lift (he : e+1 ≤ W) (hpw : (2^(e+1)).size ≤ W)
    (hd : D.natAbs.size ≤ W) (h : (roots D e).length ≤ 4)
    (v : Call (delay smaller (num e) g η) .nil (vec (roots D e)) K)
    (p4 : Spot ρ 4 (integer D)) (p1 : Spot ρ 1 (num e)) (p0 : Spot ρ 0 (delay smaller (num e) g η)) :
    Within hi ρ (vec (roots D (e+1))) (K+4*Child.fee W+3000) := by
  have co : Within ((Child.code.app (index 4)).app (index 1)) ρ
      (.pair Child.body (put [integer D,num e] Child.code ρ)) 25 :=
    (Within.app (.app .lam p4.atIndex .lam) p1.atIndex .lam).mono (by decide)
  have prev := Within.app .lam p0.atIndex (v.run .arg .literal)
  have b := Flatten.bind (children D e) (fun r _ => Child.length D e r) co prev
    (fun r hr => Child.call he hpw hd ρ (((mem_roots D e r).mp hr).1))
  rw [roots]
  have u := Nat.mul_le_mul_right (Child.fee W+500) h
  exact b.mono (by omega)

theorem loop (odd : Odd N) (he : e ≤ W) (hpw : (2^e).size ≤ W)
    (hd : (disc N).natAbs.size ≤ W) (ρ η : T) :
    Call (delay smaller (num e) (fn (disc N) ρ) η) .nil (vec (roots (disc N) e)) (cost W e) := by
  induction e with
  | zero =>
    have z := within_eval% body at (state (disc N) ρ 0 .nil) using []
    have s := head (BitYDelayCost.stop smaller (fn (disc N) ρ) η)
      (Call.body Within.lam) (Call.body z)
    rw [roots]
    exact s.mono (by simp [cost])
  | succ e ih =>
    have v := ih (by omega) (subpower Nat.prime_two hpw (show e≤e+1 by omega))
    let d := delay smaller (num e) (fn (disc N) ρ) η
    have u := lift (ρ:=recur (disc N) ρ e d) he hpw hd (binary_bound odd e) v rfl rfl rfl
    let env := state (disc N) ρ (e+1) d
    have sub := within_eval% body.right.left at env using [@BitYReaders.successor]
    have z := Within.app sub (idx 0 d (env:=env) rfl) u
    have a := BitYDelayCost.number e (fn (disc N) ρ) η
    exact (head a (Call.body Within.lam) (Call.body z)).mono (by
      have := unit_ge W
      have := small he
      unfold cost; rw [Nat.succ_mul e (tick W)]; unfold tick; omega)

theorem run (odd : Odd N) (he : e ≤ W) (hpw : (2^e).size ≤ W)
    (hd : (disc N).natAbs.size ≤ W) {x y ρ : T} {i j : ℕ}
    (a : Within x ρ (integer (disc N)) i) (b : Within y ρ (num e) j) :
    Within ((code.app x).app y) ρ (vec (roots (disc N) e)) (i+j+fee W) := by
  let v := put [integer (disc N),num e] code ρ
  have u := loop odd he hpw hd v (closure smaller (num e) v)
  have mk : Within (worker.app (index 1)) v (fn (disc N) v) 10 :=
    (Within.app .lam (idx 1 (integer (disc N)) (env:=v) rfl) .lam).mono (by decide)
  have a0 := enter u (idx 0 (num e) (env:=v) rfl) mk
  have l := Nat.mul_le_mul_right (tick W) he
  exact (Within.app (.app .lam a .lam) b a0).mono (by unfold fee cost; omega)

end Two
end BitYLocal
#print axioms BitYLocal.Two.run
