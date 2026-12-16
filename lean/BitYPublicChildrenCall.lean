module

public import BitYPublicChildrenLoop

@[expose] public section

/-! Entry to the installed four-argument children program. Charge
all arguments once, preserving the exact child-call coefficient. -/
noncomputable section
namespace BitYPublic.Children
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (push idx)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open BitYSetup.Field (OutcomeR)
open BitAuxiliaryPaidDrive (Pay ret)
open BitAuxiliaryPaidReport (children)
open BitYDelayed (smaller delay)
open BitYFlagLaunch (first second)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4600000
variable {a b c d e f g x y z t u ρ η : T} {i j k n m q N K L : ℕ} {bits rest : List Bool}

noncomputable def code := YPrograms.code.BitAuxiliaryPaidReport.children
noncomputable def main := code.right.right.right.right
variable {call : ℕ → Pay (Outcome N Word)} {qs : List ℕ} {l : ℕ}

theorem counted (visits : ∀ q ∈ qs, Visit N f q (call q) (K+L))
    (xs : RL RN qs x) (hN : Within a ρ (num N) i) (hf : Within b ρ f j)
    (hn : Within c ρ (num n) k) (hx : Within d ρ x l) (bits : List Bool) :
    let ans := children call n qs bits
    ∃ g u v y, Within (.app (.app (.app (.app code a) b) c) d) ρ g u ∧
      Call g (.bits bits) (.pair (num ans.1) y) v ∧ RReply N (RL RWord) ans.2 y ∧
      u+v ≤ i+j+k+l+clock n ans.1.size L K + 15*n.size+200 := by
  let e := push x main (push (num n) (.lam main)
    (push f (.lam (.lam main)) (push (num N) code.right ρ)))
  let η := BitYDelayCost.closure smaller (num n) e
  have stepRun : Within (.app (.app step (index 3)) (index 2)) e (worker N f e) 19 :=
    Within.app (.app .lam (idx 3 _ rfl) .lam) (idx 2 _ rfl) .lam
  let cap := T.pair (worker N f e) η
  have holdRun : Within (BitYDelayed.call smaller) cap (fetch N f e η n)
      (7+1+(15*n.size+100)+1) :=
    (recover N f e η n).run (.app .lam Within.outer.left .lam) .literal
  obtain ⟨g,u,v,y,h,t,r,l⟩ := loop visits xs n e η bits
  have body := h.run (Within.app (.app .lam (idx 1 (num n) (env:=e) rfl) .lam)
    stepRun holdRun) (idx 0 x (env:=e) rfl)
  exact ⟨_,_,_,_,Within.app (.app (.app (.app .lam hN .lam) hf .lam) hn .lam) hx body,
    t,r,by omega⟩

end BitYPublic.Children
#print axioms BitYPublic.Children.counted
