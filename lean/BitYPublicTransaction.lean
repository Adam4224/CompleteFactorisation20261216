module

public import BitYPublicRankRate
public import BitYPublicPrefixPay

@[expose] public section

/-! Uniform clocks used to compose a public retry from the paid word
reader and the generated rank transaction. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitPrivateBudgetedRank (Strip)
open BitYBackend (Cost Rate)
open BitYPublic.Transaction (Sample Request)
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
noncomputable section

def prefixLimit (M : ℕ) := (M+2)^Classical.choose prefixCost_small
def rankLimit (M : ℕ) := (M+2)^Classical.choose Sample.small + 30

variable {M W K L : ℕ} {X : ℕ→Type} {m : Cost X}

theorem prefix_rate (h : Rate 0 m) : Rate 0 (fun N x => prefixLimit (m N x)) :=
  (h.add (Rate.c 2)).pow (Classical.choose prefixCost_small)

theorem rank_rate (h : Rate 0 m) : Rate 0 (fun N x => rankLimit (m N x)) :=
  ((h.add (Rate.c 2)).pow (Classical.choose Sample.small)).add (Rate.c 30)

theorem prefix_limit (s : Strip) (h : Floor.Strip.size s + digits s ≤ M) :
    prefixCost s ≤ prefixLimit M :=
  (Classical.choose_spec prefixCost_small s).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem rank_limit (p : Request) (bits : List Bool)
    (h : Floor.Strip.size p.s + p.rank.size + p.d + W + K + L + (p.selected bits).1.size ≤ M) :
    p.work W K L bits + 30 ≤ rankLimit M :=
  Nat.add_le_add_right ((Classical.choose_spec Sample.small ⟨p,W,K,L,bits⟩).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)) 30

theorem selected_le (p : Request) (bits : List Bool) :
    (p.selected bits).1 ≤ (p.answer bits).1 := by
  change (p.selected bits).1 ≤ BitPrivateBudgetedRank.floorUnitPrice p.s*p.out.2+(p.selected bits).1
  exact Nat.le_add_left _ _

theorem rank_limit_of_answer (p : Request) (bits : List Bool)
    (h : Floor.Strip.size p.s + p.rank.size + p.d + W + K + L + (p.answer bits).1.size ≤ M) :
    p.work W K L bits + 30 ≤ rankLimit M :=
  rank_limit p bits ((Nat.add_le_add_left (Nat.size_le_size (selected_le p bits)) _).trans h)

end
end BitYFlagLaunch
#print axioms BitYFlagLaunch.rank_limit_of_answer
#print axioms BitYFlagLaunch.prefix_limit
