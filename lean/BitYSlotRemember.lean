module

public import BitYSlotAction

@[expose] public section

/-! Factor the emitted screen call into input, dispatch and the delayed chronology. -/
namespace BitYSlotControl
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000
variable {x y z ρ f w u v r b c t d g a p e cap : T} {i j k l K n : ℕ}

noncomputable def useReply := (((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app ((((((T.outer.fst.app T.arg.fst).app T.arg.snd).lam.lam.app (((index 2).app (index 1)).app (index 0)).lam.lam).app (index 1)).lam.lam.app (index 0)).app (((index 3).app (index 1)).app (index 0)).lam.lam).lam).lam.lam.lam.app ((index 2).app (index 0))).app ((pairCode.app T.nil.literal).app T.nil.literal).lam).app (((index 3).app (index 1)).app (index 0)).lam.lam).lam.lam.lam
noncomputable def query := ((((index 16).app (index 7)).app (index 6)).app ((index 0).fst.lam.app ((index 0).fst.lam.app (index 0))))
noncomputable def nextSlot := (((((((((selectTag (index 3).fst [((index 3).app (index 0)).lam.app (index 3).snd.fst, ((((index 3).app (index 1)).app (index 0)).lam.lam.app (index 3).snd.fst).app (index 3).snd.snd.fst, ((index 1).app (index 0)).lam.app (index 3).snd.fst]).lam.lam.lam.lam.app (index 3)).app ((index 3).app (index 0)).lam).app (((index 3).app (index 1)).app (index 0)).lam.lam).app ((index 1).app (index 0)).lam).lam.lam.lam.lam.app (index 1)).app (((((T.arg.app T.nil.literal).lam.app (index 7)).app ((addCode.app (index 10)).app (num 1).literal)).app (index 0)).app (index 1)).lam).app (((((T.arg.app T.nil.literal).lam.app (index 8)).app ((addCode.app (index 11)).app (num 1).literal)).app (index 1)).app (index 2)).lam.lam).app ((index 1).app ((T.tag 2).literal.mk (T.nil.literal.mk (T.nil.literal.mk ((index 0).mk (T.nil.literal.mk T.nil.literal)))))).lam)
noncomputable def prepend := (((((((((((((selectTag (index 3).fst [((((index 4).app (index 1)).app (index 0)).lam.lam.app (index 3).snd.fst).app (index 3).snd.snd.fst, ((index 2).app (index 0)).lam.app (index 3).snd.fst, ((((((((index 4).app (index 3)).app (index 2)).app (index 1)).app (index 0)).lam.lam.lam.lam.app (index 3).snd.fst).app (index 3).snd.snd.fst).app (index 3).snd.snd.snd.fst).app (index 3).snd.snd.snd.snd.fst]).lam.lam.lam.lam.app (index 3)).app (((index 4).app (index 1)).app (index 0)).lam.lam).app ((index 2).app (index 0)).lam).app (((((index 4).app (index 3)).app (index 2)).app (index 1)).app (index 0)).lam.lam.lam.lam).lam.lam.lam.lam.app (index 0)).app ((T.tag 0).literal.mk ((index 1).mk (((pairCode.app (index 5)).app (index 0)).mk T.nil.literal))).lam.lam).app ((T.tag 1).literal.mk (((pairCode.app (index 4)).app (index 0)).mk T.nil.literal)).lam).app ((T.tag 2).literal.mk (((pairCode.app ((pairCode.app (index 7)).app ((index 0).fst.lam.app ((index 0).fst.lam.app (index 5))))).app (index 3)).mk ((((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app ((index 1).app (index 0)).lam).lam.lam.lam.app ((index 6).app ((index 0).fst.lam.app ((index 0).fst.lam.app (index 5))))).app (index 3).lam).app ((pairCode.app ((pairCode.app (index 8)).app (index 0))).app (index 3)).lam).mk ((index 1).mk (((pairCode.app ((pairCode.app (index 7)).app (index 5))).app (index 0)).mk T.nil.literal))))).lam.lam.lam.lam).lam.lam.lam.lam.app (index 9)).app (((((((((selectTag (index 1).fst [((index 0).app T.nil.literal).lam.lam.app (index 1).snd.fst, ((((index 3).app (index 2)).app (index 1)).lam.lam.lam.app (index 1).snd.fst).app (index 1).snd.snd.fst, ((index 0).app T.nil.literal).lam.lam.app (index 1).snd.fst]).lam.lam.app (index 2)).app (((index 3).app (index 1)).app (index 0)).lam.lam).app ((index 1).app (index 3)).lam).lam.lam.lam.app (index 0)).app ((T.arg.mk T.nil.literal).lam.app (index 0)).lam.lam).app T.nil.literal.lam).lam.lam.app (index 39)).app (index 2)).lam).app (index 2)).app (index 0))
noncomputable def remember := (index 7).app prepend
noncomputable def replyBody := nextSlot.lam.app remember.lam
noncomputable def tailBits := (T.arg.snd.lam.app (index 2))
theorem screen_eq : screenBody = ((useReply.app query).app replyBody.lam).app tailBits := rfl

def Tagged (x : T) := ∃ tag : ℕ, tag ≤ 2 ∧ ∃ data, x = .pair (.tag tag) data
def Saved (f : T) (K : ℕ) := ∀ x w, Tagged x → Finish f x w K

theorem Saved.mono (h : Saved f i) (le : i ≤ j) : Saved f j := by
  intro x w t
  obtain ⟨u,v,s,l,a,b,c⟩ := h x w t
  exact ⟨u,v,s,l,a,b,c.trans le⟩

noncomputable def listening (ρ r x : T) := push x replyBody (push r screenBody ρ)
noncomputable def building (ρ r x z : T) := push z remember (listening ρ r x)
noncomputable def savedFn (ρ r x : T) := T.pair remember (listening ρ r x)
noncomputable def replying (ρ r x : T) := push (savedFn ρ r x) nextSlot (listening ρ r x)

theorem addRow (ρ r : T) (hx : Tagged x) (hz : Tagged z) :
    ∃ y, Within prepend (building ρ r x z) y 1200 ∧ Tagged y := by
  obtain ⟨m,hm,s,rfl⟩ := hx
  obtain ⟨n,hn,q,rfl⟩ := hz
  interval_cases n <;> interval_cases m
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 0) s) (.pair (.tag 0) q)) using []
    exact ⟨_,h.mono (by decide),0,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 1) s) (.pair (.tag 0) q)) using []
    exact ⟨_,h.mono (by decide),0,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 2) s) (.pair (.tag 0) q)) using []
    exact ⟨_,h.mono (by decide),0,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 0) s) (.pair (.tag 1) q)) using []
    exact ⟨_,h.mono (by decide),1,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 1) s) (.pair (.tag 1) q)) using []
    exact ⟨_,h.mono (by decide),1,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 2) s) (.pair (.tag 1) q)) using []
    exact ⟨_,h.mono (by decide),1,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 0) s) (.pair (.tag 2) q)) using []
    exact ⟨_,h.mono (by decide),2,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 1) s) (.pair (.tag 2) q)) using []
    exact ⟨_,h.mono (by decide),2,by decide,_,rfl⟩
  · have h := within_eval% prepend at (building ρ r (.pair (.tag 2) s) (.pair (.tag 2) q)) using []
    exact ⟨_,h.mono (by decide),2,by decide,_,rfl⟩
end
end BitYSlotControl
#print axioms BitYSlotControl.addRow
