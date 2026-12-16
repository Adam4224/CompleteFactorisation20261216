module

public import BitYBackendScalars
public import BitYArithmeticPow

@[expose] public section

/-! The common starting scalar is the leading coefficient of the first
accepted reduced class. Its bit width is bounded even on a stopped run. -/
namespace BitYScalar
open FairStoppedSuffix FairCursorLaw
open KalaiClassLaw KalaiAcceptedIdeal PrivateCanonicalProduct PrivateChronological
open MainPrivateStoppedDriver
open MainPrivateScreenScan (Caps zeroCounts)
open BitPrivateDirectDriver (Screen)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem shared_size {N : ℕ} [NeZero N]
    (draw : Cursor (Option (Reduced N))) (screen : Screen N) (caps : Caps) (fuel : ℕ)
    (bits : List Bool) {out : BitPrivateCapture.Captured N}
    (hit : (BitPrivateCapture.run draw screen caps fuel bits).1=some out) :
    out.1.size≤N.size+3 := by
  unfold BitPrivateCapture.run at hit
  generalize drawEq : draw bits = result at hit
  obtain ⟨value,tail⟩ := result
  cases value with
  | none => simp at hit
  | some x =>
    dsimp only at hit
    have a : x.a≤Nat.sqrt (4*N) := Nat.le_sqrt.mpr
      (by simpa only [pow_two] using x.leading_square_bound)
    have b := Nat.size_le_size (a.trans (Nat.sqrt_le_self _))
    have c := BitYArithmetic.size_mul 4 N
    have h4 : (4:ℕ).size=3 := by decide
    rw [h4] at c
    have width : x.a.size≤N.size+3 := by omega
    cases first : guard N (PairCode.ofAccepted x).a with
    | some d =>
      rw [first] at hit
      have eq := congrArg Prod.fst (Option.some.inj hit).symm
      rw [eq]
      exact width
    | none =>
      rw [first] at hit
      have main := BitYBackend.body_prefix draw screen caps
        (fun v : Option (BitPrivateCapture.Captured N) =>
          ∀ y, v=some y → y.1.size≤N.size+3)
        (by simp) (PairCode.ofAccepted x) fuel 0 zeroCounts
        (fun reply rest => (some ((PairCode.ofAccepted x).a,reply),rest)) tail (by
          intro reply _ rest y h
          have eq := congrArg Prod.fst (Option.some.inj h).symm
          rw [eq]
          exact width)
      exact main out hit

end BitYScalar

#print axioms BitYScalar.shared_size
