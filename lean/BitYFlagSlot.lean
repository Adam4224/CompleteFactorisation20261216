module

public import BitYFlagFamily
public import BitYFlagPhysicalDraw

@[expose] public section

/-! Per-slot costs of an actual family constructed from accepted draws. -/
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

open BitYSetup.Field (formBits)
open BitYSetup.Field.Guard (read)
open BitPublicResidentField (assemble)

noncomputable def headCost (N n q r : ℕ) :=
  buildFee N n q r + BitYBaseCalls.fee N n q r + formBits N n q r + 130

theorem resident_draw (hd : RData k N n m D d) (c : Coefficients N n d.left)
    (e : Coefficients N m d.right.left) (aux : AuxCalls D d C)
    (u b : T) (j : FieldSlot N.size) :
    let P := D.P j
    let M := C+headCost N (levels n m j) P.Q P.r
    ∃ v, Call (.pair proposalBody (capture n m d u b)) (BitYFamily.slot j) v M ∧
      RProposal N (levels n m j) P v ∧
      ∀ i, Call v.right.right.left (num i.val) (integer (P.base i)) M ∧
        (P.base i).natAbs.size ≤ M := by
  cases j with
  | none =>
    let mem := Finset.mem_product.mp (Finset.mem_sigma.mp D.z.property).1
    obtain ⟨v,hv,r,h⟩ := priced_draw mem.1 mem.2 hd.1 c hd.2.2.2.2.2.2.1
      (push .nil proposalBody (capture n m d u b))
    intro P M
    refine ⟨v,Call.body ((Within.app .lam (chosen_main n m d u b proposalBody) hv).mono ?_),
      r,fun i=>⟨(h i).1.mono ?_,(h i).2.trans ?_⟩⟩
    all_goals
      change _≤C+headCost N n D.z.val.1.1 D.z.val.1.2
      dsimp only [ofDraw]
      unfold headCost
      omega
  | some i =>
    obtain ⟨z,hz,h⟩ := aux i
    let mem := Finset.mem_product.mp (Finset.mem_sigma.mp (D.aux i).property).1
    obtain ⟨v,hv,r,q⟩ := priced_draw mem.1 mem.2 hd.2.1 e h
      (push (.pair (num i.val) .nil) proposalBody (capture n m d u b))
    intro P M
    refine ⟨v,Call.body ((Within.app .lam (chosen_aux n m d u b proposalBody i.val hz) hv).mono ?_),
      r,fun j=>⟨(q j).1.mono ?_,(q j).2.trans ?_⟩⟩
    all_goals
      change _≤C+headCost N m (D.aux i).val.1.1 (D.aux i).val.1.2
      dsimp only [ofDraw]
      unfold headCost
      omega

def Fits (D : Data k N n m) (C K : ℕ) := ∀ j : FieldSlot N.size,
  let P := D.P j
  C + headCost N (levels n m j) P.Q P.r ≤ K ∧
  access (NativeProbeIdealField.count P) ≤ K ∧
  P.Q.size≤K ∧ P.r.size≤K ∧ P.tape.length≤K ∧
  ∀ i,(read P.tape i).natAbs.size≤K

theorem ready_bundle {L M : ℕ}
    (hd : RData k N n m D d) (c : Coefficients N n d.left)
    (e : Coefficients N m d.right.left) (aux : AuxCalls D d C)
    (known : ∀ i,a i=numbers (D.P i) (width N))
    (probes : Lookups (PricedProbe D.P) M out u)
    (values : Lookups (fun _=>RNumbers) L a b)
    (fit : Fits D C K) (le : M≤K) (time : L+15≤K) :
    Ready (family D out a known) (bundle n m d u b) K := by
  rw [actual]
  intro j
  obtain ⟨v,hv,r,h⟩ := resident_draw hd c e aux u b j
  obtain ⟨p,hp,pr⟩ := probes j
  obtain ⟨z,hz,nz⟩ := values j
  obtain ⟨bad,count⟩ := number_call n m d u j hz nz
  obtain ⟨cost,fee,q,t,len,read⟩ := fit j
  let casted := fun i : Fin (a j).count =>
    (⟨i.val,(index_size D a known j) ▸ i.isLt⟩ : Fin (NativeProbeIdealField.count (D.P j)))
  choose g cert using fun i=>pr (casted i)
  exact ⟨⟨v,p,g,(level_call n m d u b j).mono (by omega),hv.mono cost,r,
    bad.mono time,count.mono time,hp.mono le,fun i=>(cert i).1.mono fee,fun i=>(cert i).2,
    fun i=>(h i).1.mono cost,q,t,len,fun i=>(h i).2.trans cost,read⟩⟩

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.ready_bundle
