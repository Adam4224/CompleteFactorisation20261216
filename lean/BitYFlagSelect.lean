module

public import BitYFlagBind

@[expose] public section

/-! Control overhead for taking the reached arm of the compiled prefix
bind. The continuation must supply a receipt only for a full prefix. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitPrivateBudgetedRank (Strip)
variable {s : Strip} {bits tail : List Bool} {x y z e : T} {a b c : ℕ}

theorem first {f t : T} (h : Call f t y k) {A B ρ : T} {i j : ℕ}
    (hf : Within A ρ f i) (ht : Within B ρ t j) :
    Within (.app A B) ρ y (i+j+k+1) := h.run hf ht

theorem second {f t u : T} (h : Call f t x k) (g : Call x u y c)
    {A B D ρ : T} {i j l : ℕ}
    (hf : Within A ρ f i) (ht : Within B ρ t j) (hu : Within D ρ u l) :
    Within (.app (.app A B) D) ρ y (i+j+k+1+l+c+1) := g.run (h.run hf ht) hu

theorem empty (h : Call (prefixClosure s e) (.bits bits) (.pair (num a) .nil) k) :
    Call (selectClosure s e) (.bits bits) (.pair (num a) .nil) (k+500) := by
  have w := within_eval% select.right.right.right at (T.pair (.bits bits) (selectClosure s e))
    using [first h]
  exact Call.body (w.mono (by omega))

theorem good (h : Call (prefixClosure s e) (.bits bits)
    (.pair (num a) (.pair (.pair (num n) (.bits tail)) .nil)) k)
    (g : Call (.pair resume e) (num n) x i)
    (t : Call x (.bits tail) (.pair (num b) y) j) :
    Call (selectClosure s e) (.bits bits) (.pair (num (a+b)) y)
      (k+i+j+15*a.size+64*b.size+500) := by
  have w := within_eval% select.right.right.right at (T.pair (.bits bits) (selectClosure s e))
    using [first h,second g t,BitYPre.add_apply]
  exact Call.body (w.mono (by omega))

theorem wrap (h : Call (selectClosure s (issue s e)) (.bits bits) (.pair (num a) y) k) :
    Call (saved s e) (.bits bits) (.pair (num ((count s).2+a)) y)
      (k+15*(count s).2.size+64*a.size+120) := by
  have w := within_eval% extra.right.right.right at (T.pair (.bits bits) (saved s e))
    using [first h,BitYPre.add_apply]
  exact Call.body (w.mono (by omega))

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.good
