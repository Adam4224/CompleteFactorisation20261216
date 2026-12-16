module

public import BitYLocalResidue

@[expose] public section

/-! Cost of the inlined, monomorphized fastPow used by the Euler tests
and by Tonelli initialization. Its nesting depth varies by call site. -/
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
open KalaiTonelli (fastPow)
namespace Power
noncomputable def flag := (YPrograms.code.instDecidableEqBool.app (index 2)).app (.literal (.bit true))
noncomputable def digit (d : ℕ) :=
  let m := getMul (index (d+5))
  let sq := (m.app (index 0)).app (index 0)
  T.branch flag sq ((m.app sq).app (index 4))
noncomputable def code (d : ℕ) :=
  (((binaryRecCode.app ((zmodNatCastBody .arg (.literal (num 1))).lam.app (index (d+2)))).app
    ((digit d).lam.lam.lam)).app (index 0)).lam.lam
noncomputable def frame (d : ℕ) (a : ZMod p) (n : ℕ) (ρ : T) :=
  put [residue p a,num n] (code d) ρ

def tick (W : ℕ) := 4*unitCost W+660
def fee (W : ℕ) := W*tick W+800

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) := by
  have c := Rate.c (X:=X)
  exact (h.left (((c 4).left (unit_rate h)).add (c 660))).add (c 800)

variable {d : ℕ} {a u : ZMod p}

theorem step (pos : 0<p) (hp : p.size ≤ window W) (hd : d ≤ 40)
    (ctx : Spot ρ d (num p)) (a u : ZMod p) (n m : ℕ) (b : Bool) :
    let env := put [.bit b,num m,residue p u] ((digit d).lam.lam.lam) (frame d a n ρ)
    Within (digit d) env (residue p (if b then u*u*a else u*u)) (tick W-40) := by
  intro env
  have spot : Spot env (d+5) (num p) := ctx.next.next.next.next.next
  have r := idx 0 (residue p u) (env:=env) rfl
  have s := multiply pos hp spot.atIndex r r
  have t := multiply pos hp spot.atIndex s (idx 4 (residue p a) (env:=env) rfl)
  cases b with
  | false =>
    have v := within_eval% flag at env using []
    exact (Within.no v s).mono (by unfold tick; omega)
  | true =>
    have v := within_eval% flag at env using []
    exact (Within.yes v t).mono (by unfold tick; omega)

noncomputable def capture (d : ℕ) (p : ℕ) (e : T) :=
  push (.pair (digit d).lam.lam e) binaryRecBody.lam
    (push (residue p 1) binaryRecBody.lam.lam e)

variable [Fact p.Prime]

theorem loop (pos : 0<p) (hp : p.size ≤ window W) (hd : d ≤ 40)
    (ctx : Spot ρ d (num p)) (a : ZMod p) (n m : ℕ) :
    Within binaryRecBody (push (num m) binaryRecBody (capture d p (frame d a n ρ)))
      (residue p (fastPow a m)) (m.size*tick W+12) := by
  let cap := capture d p (frame d a n ρ)
  induction m using Nat.binaryRec' with
  | zero =>
    rw [num_zero,fastPow,Nat.binaryRec_zero]
    exact (Within.no Within.arg Within.outer.right.right.left).mono (by simp)
  | bit b m proper ih =>
    have bpos : Nat.bit b m ≠ 0 := by
      cases b <;> simp [Nat.bit_val] at *
      omega
    rw [Nat.size_bit bpos, Nat.succ_mul, num_bit proper,fastPow,Nat.binaryRec_eq b m (.inr proper)]
    have arg := Within.arg (x:=T.pair (.bit b) (num m)) (f:=.pair binaryRecBody cap)
    have rec' := Within.app (Within.self (x:=T.pair (.bit b) (num m))) arg.right ih
    have body := step pos hp hd ctx a (fastPow a m) n m b
    have s : Within (.fst .outer) (.pair (.pair (.bit b) (num m)) (.pair binaryRecBody cap))
        (.pair (digit d).lam.lam (frame d a n ρ)) 4 := Within.outer.left
    exact (Within.yes arg (.app (.app (.app s arg.left .lam) arg.right .lam)
      rec' body)).mono (by
      have t : 40 ≤ tick W := by unfold tick; omega
      omega)

theorem run (pos : 0<p) (hp : p.size ≤ window W) (hd : d ≤ 40)
    (ctx : Spot ρ d (num p)) (hn : n.size ≤ W) {a : ZMod p} {x y : T} {i j : ℕ}
    (u : Within x ρ (residue p a) i) (v : Within y ρ (num n) j) :
    Within (((code d).app x).app y) ρ (residue p (fastPow a n)) (i+j+fee W) := by
  let e := frame d a n ρ
  have spot : Spot e (d+2) (num p) := ctx.next.next
  have start := one pos spot.atIndex
  have body := loop pos hp hd ctx a n n
  have l := Nat.mul_le_mul_right (tick W) hn
  have rec' := Within.app (.app (.app .lam start .lam)
    (Within.lam (p:=(digit d).lam.lam)) .lam) (idx 0 (num n) (env:=e) rfl) body
  exact (Within.app (.app .lam u .lam) v rec').mono (by unfold fee; omega)

end Power
end BitYLocal
#print axioms BitYLocal.Power.run
