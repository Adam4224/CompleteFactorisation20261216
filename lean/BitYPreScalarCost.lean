module

public import BitYPreResidue
public import BitYPreWidths
public import BitYMetadataRoots
public import BitYPrePasses
public import BitYCertifiedTick

@[expose] public section

/-! The emitted stage scalar computes one logarithm and one power. Its
binary intermediate values are bounded by the cofactor width. -/
namespace BitYPre

open BitXCode BitXHeap.Tree BitYCost
open BitYArithmetic (powCost powStepCost size_mul size_pow primePrice)
open BitYMetadata (rootFee rootStep log_counted)

private abbrev scalarFrame (x b ρ : T) : T := .pair x (.pair b ρ)

def scalarCost (w : ℕ) : ℕ :=
  2*powStepCost (2*w+1)+rootFee (2*w+6)+(2*w+6)*powStepCost (2*w+6)+700*w+1000

private theorem scalar_pow_cap {m n u v : ℕ} (size : n.size ≤ u) (out : max 1 (m^n).size ≤ v) :
    powCost m n ≤ u * powStepCost v +18 := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul size
  unfold powStepCost
  gcongr

theorem scalar_counted {N L ρ : T} {n l w i j : ℕ}
    (pos : 0<n) (hw : n.size≤w) (hn : Within N ρ (num n) i) (hl : Within L ρ (num l) j) :
    Within (.app (.app YPrograms.code.BitCantorStageCursor.scalar N) L) ρ
      (num (BitCantorStageCursor.scalar n l)) (i+j+scalarCost w) := by
  let square := T.app (.app powCode (index 1)) (.literal (num 2))
  let radicand := T.app (.app mulCode (.literal (num 16))) square
  let expo := T.app (.app logCode (index 0)) radicand
  let body := T.app (.app powCode (index 0)) expo
  let env := scalarFrame (num l) body (scalarFrame (num n) (.lam body) ρ)
  have a : Within (index 1) env (num n) 4 := indexed 1 rfl
  have b : Within (index 0) env (num l) 2 := indexed 0 rfl
  have sq := pow_apply a (Within.literal (y := num 2))
  have squareWidth : (n^2).size ≤ 2*w+1 := (size_pow n 2).trans (by omega)
  have squareCost : powCost n 2 ≤ 2*powStepCost (2*w+1)+18 :=
    scalar_pow_cap (by decide) (max_le (by omega) squareWidth)
  have t := mul_apply (Within.literal (y := num 16)) sq
  have val : Within radicand env (num (16*n^2)) (2*powStepCost (2*w+1)+640*w+666) := by
    have sz : (16:ℕ).size = 5 := by decide
    exact t.mono (by rw [sz]; omega)
  have len : (16*n^2).size ≤ 2*w+6 := by
    have sz : (16:ℕ).size = 5 := by decide
    exact (size_mul 16 (n^2)).trans (by rw [sz]; omega)
  have h := log_counted b val
  have logCost : rootFee (16*n^2).size ≤ rootFee (2*w+6) := by unfold rootFee rootStep; gcongr
  have ex : (Nat.log l (16*n^2)).size ≤ 2*w+6 :=
    (Nat.size_le_size (Nat.log_le_self l (16*n^2))).trans len
  have output : (l^(Nat.log l (16*n^2))).size ≤ 2*w+6 := (scalar_width pos l).trans (by omega)
  have total : powCost l (Nat.log l (16*n^2)) ≤ (2*w+6)*powStepCost (2*w+6)+18 :=
    scalar_pow_cap ex (max_le (by omega) output)
  have inner : Within body env (num (BitCantorStageCursor.scalar n l)) (scalarCost w-5) :=
    (pow_apply b h).mono (by unfold scalarCost; omega)
  change Within (.app (.app (.lam (.lam body)) N) L) ρ _ _
  exact (Within.app (Within.app Within.lam hn Within.lam) hl inner).mono (by unfold scalarCost; omega)

end BitYPre
