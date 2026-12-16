module

public import BitYLocalTimes
public import BitYLocalFirst

@[expose] public section

/-! The installed six-argument Tonelli loop passes a comparison
closure, then a counter and four evolving data arguments. This file
isolates the cost of the delayed call and the two reached cases. -/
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
variable {x y z v s g u f ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Tonelli
open KalaiTonelli (squareIndex squareTimes loop)
variable {c t r a : ZMod p} {U : T}

noncomputable def test (i d : ℕ) := ((index i).app (index 2)).app (Euler.constOne (index d))
def hit := (T.arg.mk T.nil.literal).lam.app (index 1)
noncomputable def ask :=
  ((First.code.app (index 12)).app ((subCode.app (index 4)).app (num 1).literal)).app (index 2)
noncomputable def advance :=
  let mul := getMul (index 30)
  let sq := (mul.app (index 0)).app (index 0)
  let next := (Rec.prev (index 2)).app (index 1)
  ((next.app sq).app ((mul.app (index 4)).app sq)).app ((mul.app (index 3)).app (index 0))
noncomputable def update :=
  let count := (subCode.app ((subCode.app (index 5)).app (index 0))).app (num 1).literal
  advance.lam.app ((Times.code.app count).app (index 4))
noncomputable def choose :=
  (((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app
    (index 2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app
    ((index 1).app (index 0)).lam).lam.lam.lam.app ask).app T.nil.literal.lam).app update.lam)
noncomputable def lo := (test 11 27).branch T.nil.literal hit
noncomputable def hi := (test 12 28).branch choose hit
noncomputable def body :=
  (((((((((((BitYChoices.natCases.app (index 6)).app
    (((((index 1).app (index 5)).app (index 4)).app (index 3)).app (index 2))).app
    ((((((index 1).app (index 0)).app (index 6)).app (index 5)).app (index 4)).app
      (index 3)).lam).lam.lam.lam.lam.lam.lam.lam.app (index 5)).app (index 3)).app
    (index 2)).app (index 1)).app (index 0)).app (curry 5 lo)).app (curry 6 hi)).app (index 4))
noncomputable def worker := curry 7 body
noncomputable def main :=
  let call := Rec.useAt (index 4) (worker.app (index 5))
  (((call.app (index 3)).app (index 2)).app (index 1)).app (index 0)
noncomputable def code := curry 6 main

noncomputable def fn (e : T) := T.pair (curry 5 body) e
noncomputable def state (e : T) (n m : ℕ) (u : T) (c t r : ZMod p) :=
  put [num n,u,num m,residue p c,residue p t,residue p r] (curry 6 body) e
noncomputable def zero (e : T) (m : ℕ) (c t r : ZMod p) :=
  put [num m,residue p c,residue p t,residue p r,.nil] (curry 5 lo) (state e 0 m .nil c t r)
noncomputable def more (e : T) (n m : ℕ) (u : T) (c t r : ZMod p) :=
  put [num n,num m,residue p c,residue p t,residue p r,u] (curry 6 hi) (state e (n+1) m u c t r)

def Visit (g : T) (m : ℕ) (c t r : ZMod p) (y : T) (K : ℕ) :=
  ∃ a b d f i j k l h, Call g .nil a i ∧ Call a (num m) b j ∧
    Call b (residue p c) d k ∧ Call d (residue p t) f l ∧ Call f (residue p r) y h ∧
    i+j+k+l+h ≤ K

theorem lift_zero (h : Within lo (zero ρ m c t r) y i) (η : T) :
    Visit (delay smaller (num 0) (fn ρ) η) m c t r y (i+500) := by
  have a := within_eval% body at (state ρ 0 m .nil c t r) using [h]
  have v := head (BitYDelayCost.stop smaller (fn ρ) η)
    (Call.body Within.lam) (Call.body Within.lam)
  exact ⟨_,_,_,_,_,_,_,_,_,v,Call.body .lam,Call.body .lam,Call.body .lam,Call.body a,by omega⟩

theorem lift_succ (h : Within hi (more ρ n m (delay smaller (num n) (fn ρ) η) c t r) y i) :
    Visit (delay smaller (num (n+1)) (fn ρ) η) m c t r y (i+30*(n+1).size+600) := by
  let u := delay smaller (num n) (fn ρ) η
  have a := within_eval% body at (state ρ (n+1) m u c t r) using [h,@BitYReaders.successor]
  have v := head (BitYDelayCost.number n (fn ρ) η)
    (Call.body Within.lam) (Call.body Within.lam)
  exact ⟨_,_,_,_,_,_,_,_,_,v,Call.body .lam,Call.body .lam,Call.body .lam,Call.body a,by omega⟩

theorem Visit.mono (h : Visit g m c t r y K) (l : K ≤ H) : Visit g m c t r y H := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,d,e,f,s⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,a,b,d,e,f,by omega⟩

theorem Visit.prev (h : Visit g m c t r y K) {P A B C D δ : T} {i j k l q : ℕ}
    (s : Within P δ g i) (d : Within A δ (num m) j) (v : Within B δ (residue p c) k)
    (w : Within C δ (residue p t) l) (x : Within D δ (residue p r) q) :
    Within (((((Rec.prev P).app A).app B).app C).app D) δ y (i+j+k+l+q+K+15) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,e,f,le⟩ := h
  have start := Within.app Within.lam s (a.run .arg .literal)
  exact (f.run (e.run (c.run (b.run start d) v) w) x).mono (by omega)

end Tonelli
end BitYLocal
#print axioms BitYLocal.Tonelli.lift_succ
