module

public import BitYPublicReport
public import BitYSparseReports

@[expose] public section

/-! Separate the width-dependent work at each list cell from the
metered recursive child call. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

open BitYBackend (Rate Cost)
open Transaction (Request RReport)
open FifthPrintedGateWiring (Report)
open Floor.Rank (encode)
open BitPrivateChildrenInput (childList)
open BitYPre (residueBasicCost residueInvCost)

def extra (n w L : ℕ) := 30*n.size+79*w+L+4000
def clock (n w L K : ℕ) := n*extra n w L + n*K+500
def price (N w L : ℕ) := (N.size+1)*extra (N.size+1) w L + 15*(N.size+1).size + L+1200

theorem price_mono {a b i j : ℕ} (h : a ≤ b) (g : i ≤ j) :
    price N a i ≤ price N b j := by
  unfold price extra
  gcongr

theorem price_rate {X : ℕ→Type} {w L : Cost X} (h : Rate 0 w) (g : Rate 0 L) :
    Rate 0 (fun N x=>price N (w N x) (L N x)) := by
  have c := Rate.c (X:=X)
  have r := Rate.bits.add (c 1)
  have u := (((c 30).left r.size).add ((c 79).left h)).add g
  exact (((r.left (u.add (c 4000))).add ((c 15).left r.size)).add g).add (c 1200)

def slopeFee (v : ℕ × ℕ) (q : ℕ) :=
  BitYArithmetic.divCost v.1 q + BitYArithmetic.divCost v.2 q + residueInvCost q.size +
  residueBasicCost q.size + 30*q.size + 400

def Ready (p : Request) (v : ℕ × ℕ) (s : Report) (y : T) (L : ℕ) : Prop :=
  (∀ q : ℕ, q.size ≤ 3*p.N.size+1 → slopeFee v q ≤ L) ∧
  ∀ {a b c ρ : T} {i j k : ℕ}, Within a ρ (num p.y) i → Within b ρ (integer p.bad) j →
    Within c ρ y.left k → ∃ z, Within (.app (.app (.app
      YPrograms.code.BitPrivateChildrenInput.childList a) b) c) ρ z (i+j+k+L) ∧
    RL RN (childList p.y p.bad s.factors) z

end BitYPublic.Children
#print axioms BitYPublic.Children.price_rate
