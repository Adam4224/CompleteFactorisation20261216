module

public import BitYReconstructExpand

@[expose] public section

noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}

def pointsLoop : T :=
  .branch .arg (.literal .nil)
    (.app (.mk (.literal expandLoop)
      (.mk T.arg.fst.fst.snd (.app .self T.arg.snd))) T.arg.fst.snd)
def pointsCode (x : T) := T.app pointsLoop.lam x

theorem points_loop (rs : Records) (rep : RRecords rs x) (fit : (copies rs).length.size≤B) (ρ : T) :
    Within pointsLoop (push x pointsLoop ρ) (listTree coordTree (copies rs))
      ((copies rs).length*(15*B+100)+rs.length*60+5) := by
  induction rs generalizing x with
  | nil =>
    change x=.nil at rep
    subst x
    exact (Within.no Within.arg Within.literal).mono (by simp [copies])
  | cons r rs ih =>
    obtain ⟨v,w,rfl,hr,hw⟩ := rep
    obtain ⟨_,t,rfl,hy,ht⟩ := hr
    obtain ⟨_,_,rfl,rfl,rfl⟩ := hy
    let y := T.pair (num r.1.1) (num r.1.2)
    let e := push (T.pair (.pair y t) w) pointsLoop ρ
    have u : Within .arg e (.pair (.pair y t) w) 2 := .arg
    have inc : copies (r::rs) = expand r.1.2 r.2 ++ copies rs := rfl
    rw [inc,List.length_append] at fit
    have left := (Nat.size_le_size (Nat.le_add_right _ _)).trans fit
    have right := (Nat.size_le_size (Nat.le_add_left _ _)).trans fit
    have tail := Within.app Within.self u.snd (ih hw right)
    have run := Within.app (Within.mk .literal (u.fst.fst.snd.mk tail)) u.fst.snd
      (expand_counted r.1.2 B r.2 (copies rs) ht left)
    rw [inc,List.length_append,List.length_cons,Nat.add_mul (expand r.1.2 r.2).length _ _,Nat.succ_mul rs.length 60]
    exact (u.yes run).mono (by omega)

theorem points_counted (rs : Records) (rep : RRecords rs x) (hx : Within y ρ x i)
    (fit : (copies rs).length.size≤B) :
    Within (pointsCode y) ρ (listTree coordTree (copies rs))
      (i+(copies rs).length*(15*B+100)+rs.length*60+7) :=
  (Within.app .lam hx (points_loop rs rep fit ρ)).mono (by omega)

end BitYReconstruct
#print axioms BitYReconstruct.points_counted
