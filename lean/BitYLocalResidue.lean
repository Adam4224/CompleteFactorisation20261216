module

public import BitYLocalNatural

@[expose] public section

/-! The generated monomorphized residue operations first eliminate a
case on the modulus. They reconstruct it by incrementing its predecessor.
These receipts include both operations and the cost of the selected arm. -/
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
open BitYPre (within_value residue_pos residue_width mod_mul_body mod_inv_counted mod_eq_counted)

def Spot (ρ : T) (i : ℕ) (v : T) : Prop :=
  ((fun t : T => t.right.right)^[i] ρ).left = v

theorem Spot.atIndex (s : Spot ρ i x) : Within (index i) ρ x (2*i+2) := idx _ _ s

theorem Spot.next {u p : T} (s : Spot ρ i x) : Spot (push u p ρ) (i+1) x := by
  unfold Spot
  rw [Function.iterate_succ_apply]
  exact s

def posMul := zmodMulCode.app (succCode.app (index 0))
def getMul (P : T) := ((BitYChoices.natCases.app P).app intMulCode).app posMul.lam

theorem multiply (pos : 0<p) (hp : p.size ≤ window W)
    {a b : ZMod p} {P x y ρ : T} {i j k : ℕ}
    (h : Within P ρ (num p) i) (u : Within x ρ (residue p a) j)
    (v : Within y ρ (residue p b) k) :
    Within (((getMul P).app x).app y) ρ (residue p (a*b))
      (i+j+k+2*unitCost W+100) := by
  let e := push (num (p-1)) posMul ρ
  let c := push (num p) zmodMulCode.right e
  let f := zmodMulCode.right.right.right
  let env := push (residue p b) f (push (residue p a) f.lam c)
  have m := rebuilt pos (idx 0 (num (p-1)) (env:=e) rfl)
  have q : Within posMul e (.pair zmodMulCode.right.right c) (15*p.size+11) :=
    (Within.app .lam m .lam).mono (by omega)
  have sel := nonzero pos h (Within.lam (p:=intMulCode.right)) Within.lam q
  have t := mod_mul_body pos (idx 2 (num p) (env:=env) rfl)
    (idx 1 (residue p a) (env:=env) rfl) (idx 0 (residue p b) (env:=env) rfl)
  exact (Within.app (.app sel u .lam) v t).mono (by have := basic_le hp; have := unit_ge W; omega)

def negCore := (T.outer.fst.lam.lam.app ((modCode.app
  ((subCode.app (succCode.app (index 1))).app (T.arg.lam.app (index 0)))).app
    (succCode.app (index 1)))).app T.nil.literal

def getNeg (P : T) := ((BitYChoices.natCases.app P).app intNegCode).app negCore.lam.lam

theorem negative (pos : 0<p) (hp : p.size ≤ window W)
    {a : ZMod p} {P x ρ : T} {i j : ℕ}
    (h : Within P ρ (num p) i) (u : Within x ρ (residue p a) j) :
    Within ((getNeg P).app x) ρ (residue p (-a)) (i+j+3*unitCost W+100) := by
  let c := push (num (p-1)) negCore.lam ρ
  let env := push (residue p a) negCore c
  have l : Within negCore.lam c (.pair negCore c) 1 := .lam
  have sel := nonzero pos h (Within.lam (p:=intNegCode.right)) Within.lam l
  have m := rebuilt pos (idx 1 (num (p-1)) (env:=env) rfl)
  have r := Within.app Within.lam (idx 0 (residue p a) (env:=env) rfl)
    (Within.arg (f:=.pair T.arg env))
  have answer := zmodNeg_body m.value r.value
  rw [residue_pos pos] at r
  have sub := BitYPre.sub_apply m r
  have rem := BitYPre.mod_apply sub m
  have result : Within ((T.outer.fst.lam.lam.app ((modCode.app
      ((subCode.app (succCode.app (index 1))).app (T.arg.lam.app (index 0)))).app
        (succCode.app (index 1)))).app T.nil.literal) env (residue p (-a))
      (2*unitCost W+20) := by
    have out : Within ((modCode.app ((subCode.app (succCode.app (index 1))).app
        (T.arg.lam.app (index 0)))).app (succCode.app (index 1))) env
        (residue p (-a)) (2*unitCost W) := by
      have t := unique (m.positive pos rem) answer
      rw [←t]
      have w := residue_width pos a
      have q := div_le ((Nat.size_le_size (Nat.sub_le p a.val)).trans hp) p
      exact rem.mono (by have := unit_ge W; omega)
    exact (Within.app (.app .lam out .lam) .literal Within.outer.left).mono (by omega)
  exact (Within.app sel u result).mono (by have := unit_ge W; omega)

def posPow := ((zmodPowCode.app (succCode.app (index 2))).app (index 0)).app (index 1)
def getPow (P : T) := ((BitYChoices.natCases.app P).app
  (((intPowCode.app (index 0)).app (index 1)).lam.lam)).app posPow.lam.lam.lam

theorem modPower (pos : 0<p) (hp : p.size ≤ window W) (hm : m.size ≤ window W)
    {a : ZMod p} {P x y ρ : T} {i j k : ℕ}
    (h : Within P ρ (num p) i) (u : Within x ρ (num m) j)
    (v : Within y ρ (residue p a) k) :
    Within (((getPow P).app x).app y) ρ (residue p (a^m))
      (i+j+k+2*unitCost W+150) := by
  let c := push (num (p-1)) posPow.lam.lam ρ
  let env := push (residue p a) posPow (push (num m) posPow.lam c)
  have l : Within posPow.lam.lam c (.pair posPow.lam c) 1 :=
    .lam
  have sel := nonzero pos h
    (Within.lam (p:=((intPowCode.app (index 0)).app (index 1)).lam)) Within.lam l
  have p' := rebuilt pos (idx 2 (num (p-1)) (env:=env) rfl)
  have t := BitYScalar.mod_pow_counted pos p' (idx 0 (residue p a) (env:=env) rfl)
    (idx 1 (num m) (env:=env) rfl)
  exact (Within.app (.app sel u .lam) v t).mono
    (by have := mod_pow_le hp hm; have := unit_ge W; omega)

theorem inv (pos : 0<p) (hp : p.size ≤ window W)
    {a : ZMod p} {P x ρ : T} {i j : ℕ}
    (h : Within P ρ (num p) i) (u : Within x ρ (residue p a) j) :
    Within ((zmodInvCode.app P).app x) ρ (residue p a⁻¹) (i+j+unitCost W) :=
  (mod_inv_counted pos h u).mono (by have := inverse_le hp; omega)

theorem equal (pos : 0<p) (hp : p.size ≤ window W)
    {a b : ZMod p} {P x y ρ : T} {i j k : ℕ}
    (h : Within P ρ (num p) i) (u : Within x ρ (residue p a) j)
    (v : Within y ρ (residue p b) k) :
    Within (((zmodEqCode.app P).app x).app y) ρ (.bit (decide (a=b))) (i+j+k+unitCost W) :=
  (mod_eq_counted pos h u v).mono (by have := basic_le hp; omega)

end BitYLocal
#print axioms BitYLocal.multiply
#print axioms BitYLocal.negative
#print axioms BitYLocal.modPower
