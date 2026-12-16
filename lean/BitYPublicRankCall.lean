module

public import BitYPublicRankStep

@[expose] public section

/-! The complete fourteen-operand transaction up to the reached
point handling, with the actual returned value and suffix. -/
noncomputable section
namespace BitYPublic.Transaction
open BitXCode BitYCost BitYPre
open BitXCode (index)
open BitYSparseCode (idx push)
open BitPublicPaidPivot
open BitPrivateBudgetedRank (Strip width floorUnitPrice)
open Floor.Strip (RStrip)
open AuxiliaryExecutedFrame (Mode)
open Mounted (RMode Child)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (atRank)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
variable {s : Strip} {m : Mode} {a b c x y z t u ρ : T} {i j k l n q r : ℕ}
open FifthRecursiveSourceTransaction (Result)
open Floor.Rank (decoded rep encode decode_fast price)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidPoint (extra)
variable {N rank W K : ℕ} {f g e : T} {bits : List Bool}

namespace Request
variable (p : Request) {L C : ℕ}

theorem counted {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : T} {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 : ℕ}
    (coef : ∀ l : Fin (p.d+1), Call p.v (num l.val) (integer (p.F l)) K)
    (width : ∀ l, (p.F l).natAbs.size ≤ W)
    (rest : p.Point ρ bits L C)
    (h0 : Within a0 ρ (num p.fee) i0)
    (h1 : Within a1 ρ (num p.N) i1)
    (h2 : Within a2 ρ (num p.y) i2)
    (h3 : Within a3 ρ (num p.Y) i3)
    (h4 : Within a4 ρ (p.t) i4)
    (h5 : Within a5 ρ (p.u) i5)
    (h6 : Within a6 ρ (num p.d) i6)
    (h7 : Within a7 ρ (p.v) i7)
    (h8 : Within a8 ρ (integer p.bad) i8)
    (h9 : Within a9 ρ (p.g) i9)
    (h10 : Within a10 ρ (num p.rank) i10)
    (h11 : Within a11 ρ (.bits bits) i11) :
    ∃ z, Within (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app program (.literal .nil)) (.literal .nil)) a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) ρ z
      (i0+i1+i2+i3+i4+i5+i6+i7+i8+i9+i10+i11+p.work W K L bits+30+p.visits C bits) ∧
      RBill (Drive.RResult p.N) (p.answer bits) z := by
  obtain ⟨f,i,j,y,hc,hf,h,l⟩ := p.run coef width rest
  have c : Within (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app program (.literal .nil)) (.literal .nil)) a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) ρ f (i0+i1+i2+i3+i4+i5+i6+i7+i8+i9+i10+i+28) :=
    (Within.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam) h0 .lam) h1 .lam) h2 .lam) h3 .lam) h4 .lam) h5 .lam) h6 .lam) h7 .lam) h8 .lam) h9 .lam) h10 hc).mono (by omega)
  exact ⟨_,(hf.run c h11).mono (by omega),_,_,rfl,rfl,h⟩

end Request
end BitYPublic.Transaction
#print axioms BitYPublic.Transaction.Request.counted
