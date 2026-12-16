module

public import Lean

@[expose] public section

/-! Astra 6.2. Positive rational certificates for all ten charges.
The three square roots are enclosed from above by squaring rational numbers.
No floating point or native_decide is used. -/
namespace OneNorm.Charges

structure Q where
  n : Nat
  d : Nat

instance (m : Nat) : OfNat Q m := ⟨⟨m,1⟩⟩
instance : Add Q := ⟨fun a b => ⟨a.n*b.d+b.n*a.d,a.d*b.d⟩⟩
instance : Mul Q := ⟨fun a b => ⟨a.n*b.n,a.d*b.d⟩⟩
instance : Div Q := ⟨fun a b => ⟨a.n*b.d,a.d*b.n⟩⟩
instance : Sub Q := ⟨fun a b => ⟨a.n*b.d-b.n*a.d,a.d*b.d⟩⟩

def below (a b : Q) : Bool := decide (0 < a.d ∧ 0 < b.d ∧ a.n*b.d < b.n*a.d)
def same (a b : Q) : Bool := decide (0 < a.d ∧ 0 < b.d ∧ a.n*b.d = b.n*a.d)

def base : Q := ⟨9614997,10000000⟩
def delta : Q := 83/100
def x : Q := 718/1000
def du : Q := 144225/100000
def a : Q := 5001/10000
def thetaH : Q := 122/100
def thetaL : Q := 345/100
def u := a/thetaH
def k := x/delta
def reserve : Q := ⟨1,10^9⟩
def xi : Q := ⟨1,10^10⟩
def cu : Q := ⟨9615005,10000000⟩
def b := base+reserve
def extra := 4*delta*xi
def high := thetaH/3+reserve
def low := thetaL/3+reserve
def rho := 1/(3*delta*delta*1024)
def sI := (1+a*u/(2*k))/(3*delta*1024)
def sT := (1+(a-u)/(2*k))/(3*delta*1024)
def piv := b+cu+2*reserve+4*du*xi
def h : Q := 964126/1000000
def h1 : Q := 617280/1000000
def hU : Q := 1363403/1000000
def gamma : Q := 1415/1000
def gammaU : Q := 2001/1000

def privateCharge (j : Nat) : Q :=
  b + h*⟨j,6⟩ + x*⟨12*(6-j),55⟩ + extra

/-- The high raw expression uses sI, justified by sT < sI below. -/
def others : List Q := [
  b+delta*(low+rho+reserve)+extra, b+delta*low+extra,
  b+delta*high+h1+extra, 2*b+4*reserve+extra, hU+extra,
  b+delta*(high+sI/delta+reserve)+extra, du/3+2*reserve, delta/3+extra]

set_option maxRecDepth 20000 in
theorem finiteCosts :
    below u a = true ∧ below sT sI = true ∧
    below (gamma*gamma) (3*x*h*h) = true ∧
    below (gamma*gamma*u) (3*x*h1*h1) = true ∧
    below (gammaU*gammaU) (3*x*hU*hU) = true ∧
    same piv ⟨19230002035769,10^13⟩ = true ∧
    below piv (1923001/1000000) = true ∧
    others.all (fun c => below c piv) = true ∧
    [1,2,3,4,5].all (fun j => below (privateCharge j) piv) = true := by decide

end OneNorm.Charges

#print axioms OneNorm.Charges.finiteCosts

namespace OneNorm.Charges

/-- Strict lower margins for the two rational progression savings, the
coefficient-root conditioning surplus, and the auxiliary scalar saving.
Writing each inequality with positive sides avoids truncated subtraction. -/
theorem transferMargins :
    below (17*u+15*(1-a)+64*k*(2074/10000)) (30*k) = true ∧
    below (33*u+64*k*(2799/10000)) (30*k+15*a*u) = true ∧
    below (2*u+u*u+1233/100000) (2*a) = true ∧
    (let dmin : Q := 144224/100000
     let emin : Q := 96149/100000
     below (18+32*dmin*(259/1000)) (15*dmin*dmin*emin) = true) := by decide

end OneNorm.Charges

#print axioms OneNorm.Charges.transferMargins
