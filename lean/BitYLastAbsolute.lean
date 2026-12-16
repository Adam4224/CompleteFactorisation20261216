module

public import BitYLastLookup
public import BitYLastSort

@[expose] public section

/-! Price the emitted lookup and merge sort of the absolute IDs.
The archive is shared between lookups. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (RPivots)
open NativeMixedLedger (Archive)
open BitYProbeCount (access access_succ pred)
open LiteralSelectedRows (privateID)
variable {raw k : ℕ} {A : Archive raw k} {x y u ρ : T}


def test := ((leCode.app (index 1)).app (index 0))

theorem checks (raw : ℕ) (ρ : T) :
    Checks (RAbs raw) (fun a b=> decide (a≤b)) (.pair test.lam ρ) (38*raw.size+50) := by
  rintro a _ ⟨rfl,lt⟩ b _ ⟨rfl,_⟩
  let e := push (num b) test (push (num a) test.lam ρ)
  have op := BitYPre.le_apply (idx 1 (num a) (env:=e) rfl) (idx 0 (num b) (env:=e) rfl)
  have hi := Nat.size_le_size lt.le
  exact ⟨_,Call.body (Within.lam.mono (by omega)),Call.body (op.mono (by omega))⟩

def absoluteFee (raw rows n : ℕ) :=
  (access rows+500+75)*n + sortFee n.size (38*raw.size+50) n.size n + 150

theorem absolute_body {rs : List A.Row} {ids : T}
    (hx : RRows raw A.privateRows x) (hi : RL (RIndex A) rs ids) (y u ρ : T) :
    ∃ v, Within YPrograms.code.LiteralSelectedRows.absolute.right.right.right.right
      (put [num raw,num k,.pair x (.pair y u),ids] YPrograms.code.LiteralSelectedRows.absolute ρ)
      v (absoluteFee raw A.privateRows.length rs.length) ∧
      RL (RAbs raw) (LiteralSelectedRows.absolute A rs) v := by
  let ar := T.pair x (.pair y u)
  let e := put [num raw,num k,ar,ids] YPrograms.code.LiteralSelectedRows.absolute ρ
  let code := YPrograms.code.LiteralSelectedRows.privateID
  let fn := T.pair lookupBody (put [num raw,num k,ar] code e)
  have h : Within (((code.app (index 3)).app (index 2)).app (index 1)) e fn 30 :=
    (Within.app (.app (.app .lam (idx 3 (num raw) (env:=e) rfl) .lam)
      (idx 2 (num k) (env:=e) rfl) .lam) (idx 1 ar (env:=e) rfl) .lam).mono (by decide)
  obtain ⟨v,ev,rep⟩ := filter_run (pickID (A:=A) hx y u e) hi e
  have call := Within.app (Within.app .lam h (Within.lam (p:=filterMapBody)))
    (idx 0 ids (env:=e) rfl) ev
  let cap := put [v,.pair test.lam e] sortListCode e
  have len : (rs.filterMap (privateID A)).length ≤ rs.length := List.length_filterMap_le _ _
  obtain ⟨t,c,r⟩ := sort_visits (checks raw e) rep cap rs.length.size
    (le_trans len (Nat.size_le.mp le_rfl).le) (Nat.size_le_size len)
  have bound := Nat.mul_le_mul_left ((2*(38*raw.size+50)+80*rs.length.size+600)*rs.length.size) len
  exact ⟨_,(Within.app (.app .lam call .lam) .lam (.app .lam
    (Within.outer.left.mk .arg) c)).mono (by unfold absoluteFee sortFee; omega),r⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.absolute_body
