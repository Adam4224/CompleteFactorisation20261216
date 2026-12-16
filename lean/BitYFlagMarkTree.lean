module

public import BitYFlagMark

@[expose] public section

/-! A single call computes the width. On unrestricted represented
tables a finite lookup bound suffices for extensional correctness. -/
namespace BitYFlagMark
open BitXCode BitYCost BitYFeasible
open BitYProbeCount (request fstFast sndFast RNumbers access)
open BitYSeed (Bounded betaCost)
open BitYMetadata (Vec Signed elemBase elemInput elemI)
open BitYFamily (I Lookups)
open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open BitPublicSparseReserve (markWidthWith)
open BitPrivateNumberSchedule (baseBits)
open BitPrivateInitializedSlot (columns)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
noncomputable section

variable {k N n m K : ℕ} {a : FieldSlot N.size→ProbeNumbers} {b : T}

theorem valid (h : Arrow (I N.size) (fun _=>RNumbers) a b) : ∃ K, Valid a b K := by
  have all (j : FieldSlot N.size) :
      ∃ c v, Call b (BitYFamily.slot j) v c ∧ RNumbers (a j) v := by
    obtain ⟨v,e,hv⟩ := h j _ (BitYFamily.slot_ok j)
    obtain ⟨k,hk⟩ := BitYBird.call_exists e
    exact ⟨k,v,hk,hv⟩
  choose c v l using all
  let cost := fun j=>c j+(a j).bad.natAbs.size+(a j).count.size
  have le (j : FieldSlot N.size) : cost j≤Finset.univ.sup cost :=
    Finset.le_sup (f:=cost) (Finset.mem_univ j)
  refine ⟨Finset.univ.sup cost,fun j=>⟨v j,(l j).1.mono ?_,(l j).2⟩,fun j=>?_⟩
  all_goals have z := le j; unfold cost at z ⊢; omega

noncomputable def read (k N n m b : T) :=
  T.app (.lam (BitYSeed.body mark.fast)) (.mk k (.mk N (.mk n (.mk m b))))
noncomputable def cost (k N n m K : ℕ) := (k+N.size+n+m+K+2)^BitYSeed.exp mark.fast+6

theorem counted (h : Valid a b K) {D E F G H ρ : T} {i j l p q : ℕ}
    (hk : Within D ρ (num k) i) (hN : Within E ρ (num N) j) (hn : Within F ρ (num n) l)
    (hm : Within G ρ (num m) p) (hb : Within H ρ b q) :
    Within (read D E F G H) ρ (num (markWidthWith k N n m a)) (i+j+l+p+q+cost k N n m K) := by
  let r : Job := ⟨k,N,n,m,a,b,K,h⟩
  exact (Within.app .lam (hk.mk (hN.mk (hn.mk (hm.mk hb))))
    (BitYSeed.priced mark.fast r _)).mono (by dsimp only [weight,r,cost]; omega)

end
end BitYFlagMark
set_option linter.hashCommand false in
#print axioms BitYFlagMark.counted
