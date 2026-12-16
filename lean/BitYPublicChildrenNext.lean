module

public import BitYPublicPrepend

@[expose] public section

/-! The emitted continuation after one child receipt. Only the row
case forces the predecessor closure, on the remaining exact suffix. -/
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

open ReachedFloorTrialDraft (prependWord)
open BitAuxiliaryPaidDrive (map)

noncomputable def next (p : Pay (Outcome N (List Word))) : Outcome N Word → Pay (Outcome N (List Word))
  | .failed => ret .failed
  | .factor d h => ret (.factor d h)
  | .row w => map p (prependWord w)

theorem previous (h : Call (fetch N f ρ η n) x g i)
    {a b e : T} {k l : ℕ} (u : Within a e (hold N f ρ η n) k) (v : Within b e x l) :
    Within (.app (.app (.lam (.app .arg (.literal .nil))) a) b) e g
      (k+l+i+15*n.size+110) :=
  (h.run (.app .lam u ((recover N f ρ η n).run .arg .literal)) v).mono (by omega)

theorem resumed {p : Pay (Outcome N (List Word))} {o : Outcome N Word}
    (ho : OutcomeR N RWord o z)
    (ih : Read N (fetch N f ρ η n) x bits (p bits) K) (q : ℕ) :
    Read N (.pair after (dispatch N f ρ η n q x)) z bits (next p o bits)
      (K + 15*n.size + 1600) := by
  let e := push z after (dispatch N f ρ η n q x)
  cases o with
  | failed =>
    have a := within_eval% after at e using [BitYFlagLaunch.tag (show z.left=.tag 0 from ho.1)]
    exact ⟨_,_,_,_,Call.body a,returning _ _ _,⟨_,rfl,_,_,rfl,⟨rfl,trivial⟩,bool_bits bits⟩,by omega⟩
  | factor d hd =>
    have a := within_eval% after at e using [BitYFlagLaunch.tag (show z.left=.tag 2 from ho.1)]
    exact ⟨_,_,_,_,Call.body a,returning _ _ _,
      ⟨_,rfl,_,_,rfl,⟨rfl,ho.2.1,rfl,trivial⟩,bool_bits bits⟩,by omega⟩
  | row w =>
    obtain ⟨g,i,j,y,h,u,hy,le⟩ := ih
    have a := within_eval% after at e using [BitYFlagLaunch.tag (show z.left=.tag 1 from ho.1),previous h]
    have hw : RWord w z.right.left := ho.2.1
    obtain ⟨v,hv,t⟩ := map_run (p:=p) hw u hy (push z.right.left recur e)
    exact ⟨_,_,_,_,Call.body a,hv,t,by omega⟩

end BitYPublic.Children
#print axioms BitYPublic.Children.resumed
