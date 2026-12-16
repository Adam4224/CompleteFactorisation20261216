module

public import MainInternalRecursiveExecution

@[expose] public section

/-! Astra 6.2. The natural prime and the actual marked residue enter the
bounded interpreter at the printed binary-length depth. -/
noncomputable section
namespace MainInternalRecursiveEntry
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic OriginalMainLocalCount
open OriginalMainRootedResidual MainActualDescentDepth MainActualRecursiveTree
open MainInternalRecursiveExecution MainInternalChildLoop MainInternalDepthFirst
open FifthIncomingNormalization (M)
open MainParentChildIncidences (tapeForm)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
universe u

def key (N q : ℕ) (prime : q.Prime) (cap : q≤2^firstBits N) (t : ZMod q) : Key N :=
  letI : NeZero q:=⟨prime.ne_zero⟩
  (⟨q,Nat.lt_succ_of_le cap⟩,⟨t.val,Nat.lt_succ_of_le ((ZMod.val_lt t).le.trans cap)⟩)

theorem atRoot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n e q : ℕ) (A : BaseFamily N n), n+2=mainDegree N →
      0<N → ¬N.Prime → (∀l : ℕ,l.Prime → l≤2^topBits N → ¬l∣N) →
      baseBits N≤e → (endp : e≤firstBits N) → (prime : q.Prime) → 2^baseBits N<q → (cap : q≤2^e) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(xs : List (Option ℤ)),xs.length=n+2 →
      ∀t : ZMod q,marked Q r (fieldForm A Q r) t xs → ¬failedTree A N.size.size e q Q r t xs →
      let F:=tapeForm Q r (fieldForm A Q r) xs
      ∀ {H GR GA : Type u} [Fintype GR] [Nonempty GR] [Fintype GA] [Nonempty GA]
        (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (initial : H),
      GateBounds R →
      let cap' := cap.trans (Nat.pow_le_pow_right (by decide : 0<2) endp)
      let k := key N q prime cap' t
      let U := FamilyTape N Q r GR GA N.size.size e
      budgetScale N*((univ : Finset U).filter
        (fun bits=>(MainInternalRecursiveExecution.run R fieldBad N.size.size e k bits initial).2.failedFlag=true)).card≤
        Fintype.card U := by
  filter_upwards [MainInternalRecursiveExecution.original rh grh] with N search
  intro n e q A deg npos composite rough lo hi prime bl cap Q hQ r hr xs len t mark good F
    H GR GA fgr ngr fga nga R fieldBad initial budgets cap' k U
  letI : NeZero q := ⟨prime.ne_zero⟩
  have root : MainInternalRecursiveExecution.slope k=t := ZMod.natCast_zmod_val t
  exact search n A deg npos composite rough Q hQ r hr xs len R fieldBad budgets N.size.size e k initial
    lo hi prime bl cap (by simpa only [root] using! mark) (by simpa only [root] using! good)

end MainInternalRecursiveEntry
#print axioms MainInternalRecursiveEntry.atRoot
