module

public import BitYLastFirst

@[expose] public section

/-! The installed private guard forces a single closure. Charge
the raw slot loop only when the shared coefficient gives no factor. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Private
open BitYResume (Request capture)
open BitPrivateInitializedSlot (raw)
open BitYPublic.Plan (rawCost raw_run)
open BitYBackend (Rate)
open BitYSetup (metadata)
variable {k N i j l : ℕ} (q : Request k N) {x y z : T}



noncomputable def convert :=
  ((YPrograms.code.PrivateCanonicalProduct.PairCode.ofAccepted.app (YPrograms.code.KalaiClassLaw.disc.app
    (index 8))).app (index 0))
noncomputable def test :=
  ((YPrograms.code.PrivateChronological.guard.app (index 9)).app ((index 0).fst.lam.app (index 0)))

noncomputable def route (g r : T) :=
  ((((optionRecCode.app r.lam).app
    ((pairCode.app ((T.arg.mk T.nil.literal).lam.app ((pairCode.app ((index 0).fst.lam.app
    (index 2))).app ((T.tag 0).literal.mk ((index 1).mk (T.nil.literal.mk T.nil.literal)))))).app
    (T.arg.snd.lam.app (index 4))).lam.lam).app g).app YPrograms.code.Unit.unit)

noncomputable def guardBody := onClass.right.left.right
noncomputable def slots := guardBody.right.left.right.left.right.left.right.right.right

theorem guard_installed : onClass = T.app (route test slots).lam convert := rfl

variable {g r ρ a u v w : T}

theorem route_none (h : Within g ρ .nil i) (b : Within r (push .nil r ρ) v j) :
    Within (route g r) ρ v (i+j+500) := by
  have c := within_eval% (route g r) at ρ using [h,b]
  exact c.mono (by omega)

theorem route_some (h : Within g ρ (.pair a .nil) i) (r : T) :
    ∃ y, Within (route g r) ρ y (i+500) := by
  have c := within_eval% (route g r) at ρ using [h]
  exact ⟨_,c.mono (by omega)⟩

def Shared (ρ : T) (L : ℕ) :=
  ∃ p t i j, Within convert ρ p i ∧ Within test (push p guardBody ρ) t j ∧
    ((∃ a, t=.pair a .nil ∧ i+j≤L) ∨ (t=.nil ∧ ∃ v l,
      Within slots (push .nil slots (push p guardBody ρ)) v l ∧ i+j+l≤L))

theorem shared_paid (h : Shared ρ i) :
    ∃ v, Within onClass ρ v (i+510) := by
  obtain ⟨p,t,k,j,c,a,tag⟩ := h
  rcases tag with ⟨u,rfl,le⟩|⟨rfl,v,l,b,le⟩
  · obtain ⟨_,r⟩ := route_some a slots
    exact ⟨_,(Within.app .lam c r).mono (by omega)⟩
  · exact ⟨_,(Within.app .lam c (route_none a b)).mono (by omega)⟩

theorem started {B : ℕ} (call : Call x (.bits q.bits) (.pair (.pair u .nil) w) i)
    (h : Shared (firstEnv q x y u w) B) : First q x y (i+B+510) := by
  obtain ⟨v,c⟩ := shared_paid h
  exact ⟨_,_,_,call,Or.inr ⟨u,v,_,rfl,c,by omega⟩⟩

end Private
end
end BitYLast
#print axioms BitYLast.Private.shared_paid
#print axioms BitYLast.Private.started
