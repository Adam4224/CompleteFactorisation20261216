module

public import BitYFlagDrawAccess

@[expose] public section

/-! Select the unique loaded main or auxiliary draw. The program never
repeats the field sampler and never inspects a support proof. -/
namespace BitYFlag
open BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot)
open BitYSetup (RSeed)
open BitYProbeCount (RProposal RNumbers FinCalls)
open BitYFamily (I Q slot Lookups)
open LateOpenedProbePayoff (Data)
open LateOpenedFamilyBudget (levels)
open NativeLateMainJointLaw (Tape)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open BitPublicResidentField (family)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000
noncomputable section

open BitYSparseCode (push idx)
open BitYBaseCalls (Coefficients)
open BitYProbeCount (evaluation_unique)
open LateOpenedFieldColumns (ofDraw)
open FifthIncoming (fieldPrimes offsets)
variable {N n k m H C K : ℕ} {d x y t b u : T}

open BitYProbeCount (access)
variable [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}

def capture (n m : ℕ) (d u b : T) := T.pair (.pair (num n) (num m)) (.pair d (.pair u b))

def chosen : T :=
  let s := T.fst (.snd .outer)
  let z := T.fst (.snd (.snd (.snd (.snd (.snd (.snd s))))))
  let aux := T.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd s)))))))
  .branch .arg (.mk (.fst (.fst .outer)) (.mk (.fst s) z))
    (.mk (.snd (.fst .outer)) (.mk (.fst (.snd s)) (.app aux (.fst .arg))))

noncomputable def proposalBody := T.app (.lam drawBody) chosen

theorem chosen_main (n m : ℕ) (d u b p : T) :
    Within chosen (push .nil p (capture n m d u b))
      (drawArg n d.left d.right.right.right.right.right.right.left) 40 := by
  have s : Within (.fst (.snd .outer)) (push .nil p (capture n m d u b)) d 5 := Within.outer.right.left
  exact (Within.no Within.arg (Within.outer.left.left.mk
    (s.fst.mk s.snd.snd.snd.snd.snd.snd.fst))).mono (by decide)

theorem chosen_aux (n m : ℕ) (d u b p : T) (i : ℕ) {z : T}
    (h : Call d.right.right.right.right.right.right.right.left (num i) z C) :
    Within chosen (push (.pair (num i) .nil) p (capture n m d u b))
      (drawArg m d.right.left z) (C+45) := by
  have s : Within (.fst (.snd .outer))
      (push (.pair (num i) .nil) p (capture n m d u b)) d 5 := Within.outer.right.left
  exact (Within.yes Within.arg (Within.outer.left.right.mk
    (s.snd.fst.mk (h.run s.snd.snd.snd.snd.snd.snd.snd.fst Within.arg.left)))).mono (by omega)

theorem proposal_exact (hd : RData k N n m D d) (u b : T) :
    Arrow (I N.size) (fun j=>RProposal N (levels n m j)) D.P
      (.pair proposalBody (capture n m d u b)) := by
  intro j x hx
  cases j with
  | none =>
    change x=.nil at hx
    subst x
    let member := Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
    obtain ⟨v,ev,hv⟩ := draw_exact (hq:=member.1) (hr:=member.2) hd.1 hd.2.2.2.2.2.2.1
      (push .nil proposalBody (capture n m d u b))
    exact ⟨v,⟨_,_,rfl,.app .lam (chosen_main n m d u b proposalBody).value ev⟩,hv⟩
  | some i =>
    obtain ⟨_,rfl,rfl⟩ := hx
    obtain ⟨z,ez,hz⟩ := hd.2.2.2.2.2.2.2.1 i _ rfl
    obtain ⟨c,hc⟩ := BitYBird.call_exists ez
    let member := Finset.mem_product.mp (Finset.mem_sigma.mp (D.aux i).property).1
    obtain ⟨v,ev,hv⟩ := draw_exact (hq:=member.1) (hr:=member.2) hd.2.1 hz
      (push (.pair (num i.val) .nil) proposalBody (capture n m d u b))
    exact ⟨v,⟨_,_,rfl,.app .lam (chosen_aux n m d u b proposalBody i.val hc).value ev⟩,hv⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.proposal_exact
