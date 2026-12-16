module

public import BitYSlotRemember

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

variable {m : ℕ}

theorem save (hf : ∀ z, Within (index 7) (building ρ r x z) f 16) (h : Saved f K) (hx : Tagged x) :
    Saved (savedFn ρ r x) (K+1300) := by
  intro z w hz
  obtain ⟨y,how,ok⟩ := addRow ρ r hx hz
  obtain ⟨u,v,i,j,m,t,l⟩ := h y w ok
  have h7 := hf z
  exact ⟨u,v,_,j,Call.body (m.run h7 how),t,by omega⟩

noncomputable def useBody := useReply.right.right.right
noncomputable def tryEnv (ρ v f w : T) := put [v,f,w] useReply ρ

theorem readInput (hc : Call v w y k) {s : T} {A B : ℕ}
    (h : Within (index 2) s v A) (u : Within (index 0) s w B) :
    Within ((index 2).app (index 0)) s y (A+B+k+1) := hc.run h u

theorem serve (hc : Call f x u k) (hd : Call u t y m) {s : T} {A B C : ℕ}
    (h : Within (index 3) s f A) (a : Within (index 1) s x B) (b : Within (index 0) s t C) :
    Within (((index 3).app (index 1)).app (index 0)) s y (A+B+k+1+C+m+1) :=
  hd.run (hc.run h a) b

theorem missing (ρ f : T) (h : Call v w .nil i) :
    ∃ y, Within useBody (tryEnv ρ v f w) y (i+500) := by
  have pay := within_eval% useBody at (tryEnv ρ v f w) using [readInput h]
  exact ⟨_,pay.mono (by omega)⟩

theorem present_reply (ρ : T) (h : Call v w (.pair (.pair x t) .nil) i)
    (u : Finish f x t j) :
    ∃ y, Within useBody (tryEnv ρ v f w) y (i+j+500) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := u
  have pay := within_eval% useBody at (tryEnv ρ v f w) using [readInput h,serve a b]
  exact ⟨_,pay.mono (by omega)⟩

end
end BitYSlotControl
#print axioms BitYSlotControl.present_reply
