module

public import BitYLocalTonelliLoop

@[expose] public section

/-! The active case finds a square index, computes one repeated
square and reuses its result. The syntax squares b twice on the
recursive call, so all four modular multiplications are charged. -/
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
variable [Fact p.Prime]

theorem advance_run (hp : p.size ≤ W) (ctx : Spot ρ 30 (num p))
    (p0 : Spot ρ 0 (residue p a)) (p1 : Spot ρ 1 (num i)) (p2 : Spot ρ 2 u)
    (p3 : Spot ρ 3 (residue p r)) (p4 : Spot ρ 4 (residue p t))
    (h : Visit u i (a*a) (t*(a*a)) (r*a) y H) :
    Within advance ρ y (H+8*unitCost W+800) := by
  have pos := (Fact.out : p.Prime).pos
  have b := p0.atIndex
  have sq := multiply pos (relax hp) ctx.atIndex b b
  have tm := multiply pos (relax hp) ctx.atIndex p4.atIndex sq
  have rm := multiply pos (relax hp) ctx.atIndex p3.atIndex b
  exact (h.prev p2.atIndex p1.atIndex sq tm rm).mono (by omega)

theorem update_run (hp : p.size ≤ W) (ctx : Spot ρ 29 (num p)) (hm : m ≤ W) (hi : i ≤ W)
    (p0 : Spot ρ 0 (num i)) (p1 : Spot ρ 1 u)
    (p2 : Spot ρ 2 (residue p r)) (p3 : Spot ρ 3 (residue p t))
    (p4 : Spot ρ 4 (residue p c)) (p5 : Spot ρ 5 (num m))
    (h : let b := squareTimes (m-i-1) c
         Visit u i (b*b) (t*(b*b)) (r*b) y H) :
    Within update ρ y (H+Times.fee W+10*unitCost W+900) := by
  let b := squareTimes (m-i-1) c
  let e := push (residue p b) advance ρ
  have s := nSub (small hm) (small hi) p5.atIndex p0.atIndex
  have m' : m-i ≤ W := by omega
  have size : Nat.size 1 ≤ window W := by rw [show Nat.size 1=1 from rfl]; unfold window; omega
  have j := nSub (small m') size s Within.literal
  have q := Times.run hp ctx (by omega : m-i-1 ≤ W) j p4.atIndex
  have z : Spot e 0 (residue p b) := rfl
  have k := advance_run hp ctx.next z p0.next p1.next p2.next p3.next h
  exact (Within.app .lam q k).mono (by omega)

theorem ask_run (hp : p.size ≤ W) (ctx : Spot ρ 28 (num p)) (hm : m ≤ W)
    (p2 : Spot ρ 2 (residue p t)) (p4 : Spot ρ 4 (num m))
    (eq : Spot ρ 12 (comparator p η)) :
    Within ask ρ (First.value (squareIndex (m-1) t)) (First.fee W+unitCost W+60) := by
  have size : Nat.size 1 ≤ window W := by rw [show Nat.size 1=1 from rfl]; unfold window; omega
  have k := nSub (small hm) size p4.atIndex Within.literal
  exact (First.run hp ctx (by omega : m-1 ≤ W) eq.atIndex k p2.atIndex).mono (by omega)

theorem failure (h : Within ask ρ .nil K) :
    Within choose ρ .nil (K+300) := by
  have q := within_eval% choose at ρ using [h]
  exact q.mono (by omega)

theorem success (h : Within ask ρ (.pair (num i) .nil) K)
    (q : Within update (push (num i) update ρ) y H) :
    Within choose ρ y (K+H+300) := by
  have z := within_eval% choose at ρ using [h,q]
  exact z.mono (by omega)

def tick (W : ℕ) := First.fee W+Times.fee W+14*unitCost W+4000
def cost (W n : ℕ) := (n+1)*tick W
def fee (W : ℕ) := cost W W+240

theorem fee_rate {X : ℕ → Type} {w : Cost X} (h : Rate 0 w) :
    Rate 0 (fun N x => fee (w N x)) := by
  have c := Rate.c (X:=X)
  have t := ((First.fee_rate h).add (Times.fee_rate h)).add ((c 14).left (unit_rate h))
  exact ((h.add (c 1)).left (t.add (c 4000))).add (c 240)

end Tonelli
end BitYLocal
#print axioms BitYLocal.Tonelli.update_run
#print axioms BitYLocal.Tonelli.ask_run
