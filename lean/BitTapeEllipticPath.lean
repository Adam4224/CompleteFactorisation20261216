module

public import BitTapeEllipticStep

@[expose] public section

/-! Reclaim the local evaluator on each tick of a guarded scan. -/
noncomputable section
namespace BitTape.Elliptic
open BitXCode BitYCost BitYPre BitYPrivate
open GuardedCantorArithmetic GuardedEllipticArithmetic
open GuardedEllipticStreaming (scan runPrime)
open GuardedEllipticStages (upper)
open BitCantorDenseTrial (reported)
open NativeLiteralPrimeTest (test)
open TreeIO (width Path)
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
variable {n : ℕ}

theorem answer_width (ctx : T) (v : Option (SmallFactorBranch.Divisor n)) :
    width (answer ctx v)≤width ctx+4*n.size+4 := by
  unfold answer
  rw [TreeIO.pair_width]
  have := Genus.width_result v
  omega

theorem res_width (pos : 0<n) (a : ZMod n) : width (residue n a)≤4*n.size+1 := by
  rw [residue_pos pos]
  have := Genus.width_num a.val
  have := residue_width pos a
  omega

theorem pt_width (pos : 0<n) (P : RawPoint (ZMod n)) :
    width (affineTree P)≤8*n.size+3 := by
  cases P with
  | infinity => simp [affineTree]
  | affine a b =>
    rw [affineTree,TreeIO.pair_width]
    have := res_width pos a
    have := res_width pos b
    omega

def allowance (n R U z : ℕ) := z+20*n.size+8*R.size+4*U.size+20
def scanRoom (n R U z : ℕ) := 2*allowance n R U z + scanCost n R U

theorem fits (big : 1<n) (ctx : T) (A : ZMod n) (U R count r : ℕ) (hr : r+count≤R)
    (P : RawPoint (ZMod n)) :
    width (atScan ctx A U count r P)≤allowance n R U (width ctx) := by
  simp only [atScan,ellipticScanInput,ellipticScanParams,TreeIO.pair_width,allowance]
  have pos : 0<n := by omega
  have := Genus.width_num n
  have := res_width pos A
  have := pt_width pos P
  have := Genus.width_num count
  have := Genus.width_num r
  have := Genus.width_num U
  have := Nat.size_le_size (show r≤R by omega)
  have := Nat.size_le_size (show count≤R by omega)
  omega

theorem fitsEnd (ctx : T) (R U : ℕ) (z : Result (RawPoint (ZMod n))) :
    width (endScan ctx z)≤allowance n R U (width ctx) :=
  (answer_width ctx _).trans (by unfold allowance; omega)

theorem path (big : 1<n) (ctx : T) (A : ZMod n) (y R count r : ℕ)
    (hr : r+count≤R) (P : RawPoint (ZMod n)) :
    Path program (scanRoom n R (upper y) (width ctx))
      (atScan ctx A (upper y) count r P)
      (endScan ctx (scan A test y count r P)) (count+1) := by
  induction count generalizing r P with
  | zero =>
    rw [scan]
    have := fits big ctx A (upper y) R 0 r hr P
    have := fitsEnd ctx R (upper y) (.ok P)
    exact .last (stop ctx A _ R _ _) (by unfold scanRoom; first | omega | (dsimp only [Result.bind,next];omega)) (by omega)
  | succ count ih =>
    rw [stage_scan]
    have st := advance big ctx A (upper y) R count r (by omega) P
    have start := fits big ctx A (upper y) R (count+1) r hr P
    have tail : r+1+count≤R := by omega
    cases h : stage A (upper y) r P with
    | factor d =>
      rw [h] at st
      have := fitsEnd (n:=n) ctx R (upper y) (.factor d)
      exact .last st (by unfold scanRoom; first | omega | (dsimp only [Result.bind,next];omega)) (by omega)
    | invalid =>
      rw [h] at st
      have := fitsEnd (n:=n) ctx R (upper y) .invalid
      exact .last st (by unfold scanRoom; first | omega | (dsimp only [Result.bind,next];omega)) (by omega)
    | ok Q =>
      rw [h] at st
      have := fits big ctx A (upper y) R count (r+1) tail Q
      exact .next st (by unfold scanRoom; first | omega | (dsimp only [Result.bind,next];omega)) (ih _ tail Q)
end BitTape.Elliptic
#print axioms BitTape.Elliptic.path
