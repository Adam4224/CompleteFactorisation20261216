module

public import BitYReconstructRowsMount
public import BitYReconstructRowsWidths

@[expose] public section

/-! Charge the fixed archive program on every reached private log and
pivot table, using the original public backend debit. -/
noncomputable section
namespace BitYReconstruct.Rows
open Filter BitXCode BitYCost BitYReconstruct
open BitYBackend (Call Cost Rate)
open BitYReconstructArchive (Valid RIndex width)
open BitPrivateInitializedSlot (raw)
open BitPublicBackendClock (runRows)
open BitPublicBackendReserve (public_ceiling)
open LiteralArchiveSquare (itinerary)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def proposalLimit (N B C d : ℕ) := (N.size+B+C+2)^d

def fieldLimit (N B C d : ℕ) :=
  Field.price B N N.size C (proposalLimit N B C d) (answerWork ((0:ℕ).size+N.size+B) (recoverWork B))

def reachedPrice (N B C d : ℕ) := work 0 N N.size B C B (fieldLimit N B C d)+380

private theorem absorb (fee debit base : ℕ) :
    base+fee*(debit+1)+380 ≤ base+(fee+380)*(debit+1) := by
  rw [Nat.add_mul]
  have h := Nat.mul_le_mul_left 380 (Nat.le_add_left 1 debit)
  simp only [Nat.mul_one] at h
  omega

theorem debit_bits {k N : ℕ} (x : Call k N) :
    (runRows 0 x.archive x.F x.ids).2.size ≤ inputWidth x := by
  let _ := x.nz
  exact (Nat.size_le_size (public_ceiling 0 x.archive x.F x.ids)).trans (inputLimits x).2.2.2.2.1

theorem reached_fits {k N : ℕ} (x : Call k N)
    (vol : ∀ r, BitYSparse.volume (x.archive.record r) ≤ inputWidth x) :
    Fits 0 x.archive x.F x.ids (inputWidth x) (inputWidth x) := by
  have lim := inputLimits x
  refine ⟨lim.1,vol,lim.2.2.1,lim.2.2.1,lim.2.1,?_,debit_bits x⟩
  exact (Nat.le_add_right N.size.size _).trans lim.1

theorem reached_app {k N C d i j l m u p h : ℕ} {E D K M R F I x f y ρ : T}
    (v : Call k N) (big : 1<N)
    (vol : ∀ r, BitYSparse.volume (v.archive.record r) ≤ inputWidth v)
    (proposals : ∀ N n C, proposalFee N n C ≤ (N.size+n+C+2)^d)
    (ar : Valid v.archive x) (hi : RL (RIndex v.archive) v.ids y) (ready : BitYFlag.Ready v.F f C)
    (hn : Within E ρ (num N) i) (hd : Within D ρ (num (raw k N)) j) (hk : Within K ρ (num N.size) l)
    (ha : Within M ρ (num 0) m) (hr : Within R ρ x u) (hf : Within F ρ f p) (hy : Within I ρ y h) :
    Within (applySeven runRowsCode E D K M R F I) ρ
      (runTree (outcomeTree (residue N)) (runRows 0 v.archive v.F v.ids))
      (i+j+l+m+u+p+h+reachedPrice N (inputWidth v) C d*((runRows 0 v.archive v.F v.ids).2+1)) := by
  have fees (s : NativeMixedLedger.FieldSlot N.size) :
      proposalFee N (v.F.level s) C ≤ proposalLimit N (inputWidth v) C d := by
    refine (proposals N (v.F.level s) C).trans ?_
    have fit := level_le v s
    exact Nat.pow_le_pow_left (show N.size+v.F.level s+C+2≤N.size+inputWidth v+C+2 by omega) d
  let B := inputWidth v
  let U := fieldLimit N B C d
  have fields : Itinerary.Fields 0 v.archive v.F v.ids (itinerary N.size) (Field.closure 0 N x f y answer) U B :=
    Field.fields (L:=proposalLimit N B C d) (B:=B) recover_paid big ar hi ready
      (level_le v) fees 0 (itinerary N.size) .nil
  have executes : Within (applySeven runRowsCode E D K M R F I) ρ
      (runTree (outcomeTree (residue N)) (runRows 0 v.archive v.F v.ids))
      (i+j+l+m+u+p+h+work 0 N N.size B C B U*((runRows 0 v.archive v.F v.ids).2+1)+380) :=
    mounted_app (B:=B) (W:=B) (U:=U) (fallback:=fallback) (answer:=answer) big ar hi ready
      (reached_fits v vol) fields hn hd hk ha hr hf hy
  exact executes.mono (absorb _ _ _)

end BitYReconstruct.Rows
end
#print axioms BitYReconstruct.Rows.reached_app
