module

public import BitYSlotReached
public import BitYLastIterate

@[expose] public section

namespace BitYSlotControl
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000
variable {x y z ρ f w u v r b c t d g a p e cap : T} {i j k l K n : ℕ}
open BitYPrivate (rowTree pairCodeTree)
open KalaiClassLaw (Reduced disc)
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (Row Slot)
variable {N M P A D R W B : ℕ}
open BitYLast.Private (OneStep PaidDraw screener policy rowLimit whereSlot)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
open BitYResume (Request)

theorem one (installed : Installed) (q : Request k N) (big : 4≤N)
    (ready : ∀ x, Start (screener q x) N (rowLimit q) B P) :
    OneStep q (perSlot N (BitPrivateInitializedSlot.raw k N) B) (P+100) := by
  intro x _ _ D draw I u t _ _ _ _ _
  obtain ⟨V,ok,init⟩ := ready x
  let ρ := whereSlot q x u (.bits t) I
  let p := pairCodeTree (.ofAccepted I)
  let m := BitPrivateInitializedSlot.raw k N
  let g := screener q x
  let a := policy q
  let e := startEnv ρ x g a p m
  let cap := capture m e
  let A := perSlot N m B+D
  let R := rowLimit q
  refine ⟨state m V,?_,0,P,100,t,rfl,by omega,rfl,init ρ,?_,rfl⟩
  · constructor
    · rintro n b c f w K ⟨s,W,L,bits,_,_,_,cr,_⟩
      exact ok.counts c W cr
    · rintro n b c f w K ⟨s,W,L,bits,_,_,_,_,saved,rfl⟩ z (rfl|rfl) <;>
        exact saved.mono (Nat.le_add_left L W) _ _ ⟨2,by decide,_,rfl⟩
    · rintro n b c f w K ⟨s,W,L,bits,rfl,full,rfl,cr,saved,rfl⟩ _ room cont
      obtain ⟨z,call,rep⟩ := draw bits
      let res := KalaiBinaryClassCursor.accepted q.rh q.grh N (drawLimits N (BitPrivateInitializedSlot.raw k N)) bits
      let G := charge R m.size A n (W+L)
      have run : ∀ J y, res.1=some J → BitYClassRetry.answer J y →
          ∃ v, Within participate (frameAt x g a p e cap n s c f (.bits bits) y (.bits res.2))
            v (G+15*m.size+perSlot N m B-550) := by
        intro J y _ ans
        exact next_action I J big installed ok cont full cr saved room ans (idx 35 (num N) rfl)
      obtain ⟨v,h⟩ := tried res call rep run
      exact ⟨v,h.mono (by change D+(G+15*m.size+perSlot N m B-550)+550≤G+A+15*m.size+300
                          unfold A perSlot; omega)⟩
  · exact fun z w _ => close ρ z w
end
end BitYSlotControl
#print axioms BitYSlotControl.one
