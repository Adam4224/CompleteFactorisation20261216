module

public import BitXCodeZModRoots
public import BitXStruct
public import KalaiLocalRootCRT

@[expose] public section

/-! The type of each local root and its selector depend on that
position's modulus. The tuple is an ordinary right-nested product. -/
namespace BitXCode
open KalaiLocalRootCRT KalaiLocalRootProgram KalaiPhysicalFilter

def RLocal (D : ℤ) : ∀ ms, Rel (LocalRoots D ms)
  | [] => Erased Unit
  | m::ms => RP (RModularRoot D m) (RLocal D ms)

def RTables (D : ℤ) (Q : ∀ m, Rel (Code D m)) : ∀ ms, Rel (Tables D ms)
  | [] => Erased Unit
  | m::ms => RP (Q m) (RTables D Q ms)
end BitXCode
