module

public import BitYReconstructLow
public import BitYUniform

@[expose] public section

/-! Supply the actual proposal from the resident family. The program
uses just the proposal, the level and N. The polynomial also bounds the
dimensions and coefficient bit lengths used by the order arithmetic. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYFeasible
open BitYMetadata (Signed Vec elemI elemBase vector_rel)
open BitYSetup.Field.Guard
open NativeMixedLedger (Family FieldSlot)
open NativeInitializedField (Proposal)
open LiteralPhysicalFieldData (low)
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

open BitYProbeCount (RProposal)
variable {N n k K : ℕ} {F : Family N k} {j : FieldSlot k} {f u : T}

noncomputable def proposalArg :=
  let z := T.arg.snd.snd
  T.arg.fst.mk (T.arg.snd.fst.mk (z.fst.mk (z.snd.fst.mk (z.snd.snd.fst.mk z.snd.snd.snd.fst))))

noncomputable def proposalInit := T.app (.lam (BitYSeed.body Low.fast)) proposalArg

noncomputable def proposalPower := max (BitYSeed.exp Low.fast) (Classical.choose Low.sizes)
noncomputable def proposalFee (N n K : ℕ) := (N.size+n+5*K+2)^proposalPower + 100

noncomputable def proposalTree (P : Proposal N n) :=
  T.pair (wordTree (low P)) (.pair (integer P.A) (residue N ((P.A : ZMod N)*P.m)))

noncomputable def proposalInput (P : Proposal N n) (big : 0<N) (u : T) (K : ℕ)
    (request : ∀ i : Fin (n+2+1),Call u.right.right.left (num i.val) (integer (P.base i)) K)
    (base : ∀ i,(P.base i).natAbs.size ≤ K) (tape : ∀ i,(read P.tape i).natAbs.size ≤ K) : Input :=
  ⟨N,n,P.Q,P.r,P.base,u.right.right.left,P.tape,K,K,big,request,base,tape⟩

theorem proposal_run (P : Proposal N n) (big : 0<N) (h : RProposal N n P u)
    (request : ∀ i : Fin (n+2+1),Call u.right.right.left (num i.val) (integer (P.base i)) K)
    (base : ∀ i,(P.base i).natAbs.size ≤ K) (tape : ∀ i,(read P.tape i).natAbs.size ≤ K)
    (q : P.Q.size ≤ K) (r : P.r.size ≤ K) (len : P.tape.length ≤ K) (ρ : T) :
    Within proposalInit (.pair (.pair (num N) (.pair (num n) u)) ρ)
      (proposalTree P) (proposalFee N n K) ∧
    P.A.natAbs.size ≤ proposalFee N n K ∧ (low P).length ≤ proposalFee N n K ∧
      ∀ a ∈ low P, a.natAbs.size ≤ proposalFee N n K := by
  let s := proposalInput P big u K request base tape
  let e := T.pair (.pair (num N) (.pair (num n) u)) ρ
  have le : weight s≤N.size+n+5*K := by
    dsimp only [s,proposalInput,weight]
    omega
  have bound (m : ℕ) (hm : m≤proposalPower) : (weight s+2)^m ≤ (N.size+n+5*K+2)^proposalPower :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right le _) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have head : Within proposalArg e (input s) 60 := by
    unfold input
    dsimp only [s,proposalInput]
    rw [←h.1,←h.2.1,←tree_exact h.2.2.2.1]
    have z : Within T.arg.snd.snd e u 4 := Within.arg.snd.snd
    exact (Within.arg.fst.mk (Within.arg.snd.fst.mk (z.fst.mk (z.snd.fst.mk
      (z.snd.snd.fst.mk z.snd.snd.snd.fst))))).mono (by decide)
  obtain ⟨a,b,c⟩ := Classical.choose_spec Low.sizes s
  have eq := bound (Classical.choose Low.sizes) (le_max_right _ _)
  refine ⟨?_,a.trans (eq.trans (Nat.le_add_right _ _)),b.trans (eq.trans (Nat.le_add_right _ _)),
    fun v hv => (c v hv).trans (eq.trans (Nat.le_add_right _ _))⟩
  have cost := bound (BitYSeed.exp Low.fast) (le_max_left _ _)
  exact (Within.app .lam head (BitYSeed.priced Low.fast s _)).mono (by unfold proposalFee; omega)

theorem proposal_counted (big : 1<N) (s : BitYFlag.Slot F j f K) (ρ : T) :
    Within proposalInit (.pair (.pair (num N) (.pair (num (F.level j)) s.u)) ρ)
      (proposalTree (F.proposal j)) (proposalFee N (F.level j) K) :=
  (proposal_run _ (by omega) s.correct s.request s.base s.tape s.Q s.r s.len ρ).1

theorem proposal_bound (big : 1<N) (s : BitYFlag.Slot F j f K) :
    let P := F.proposal j
    let B := proposalFee N (F.level j) K
    P.A.natAbs.size ≤ B ∧ (low P).length ≤ B ∧ ∀ a ∈ low P, a.natAbs.size ≤ B :=
  (proposal_run _ (by omega) s.correct s.request s.base s.tape s.Q s.r s.len .nil).2

theorem proposal_poly : ∃ d, ∀ N n K : ℕ, proposalFee N n K ≤ (N.size+n+K+2)^d := by
  let w := fun s : ℕ × ℕ × ℕ => s.1.size+s.2.1+s.2.2
  have v : Small w (fun s => s.1.size+s.2.1+5*s.2.2+2) :=
    (((Small.const 5).mul Small.scale).add (.const 2)).mono (by intro s; unfold w; omega)
  obtain ⟨d,h⟩ := (v.pow proposalPower).add (.const 100)
  exact ⟨d,fun N n K => h (N,n,K)⟩
end BitYReconstruct
#print axioms BitYReconstruct.proposal_counted
#print axioms BitYReconstruct.proposal_bound
#print axioms BitYReconstruct.proposal_poly
