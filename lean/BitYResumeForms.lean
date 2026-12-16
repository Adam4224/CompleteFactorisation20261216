module

public import BitYPreCutoff
public import BitYResumeRequest
public import BitYPublicLookups

@[expose] public section

/-! Partial application of the auxiliary form stored in the public
continuation. Calls reindex the exact main/auxiliary table. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000
open BitYFlag (RData AuxCalls PricedProbe)
open BitYFamily (Lookups)
open BitYProbeCount (access)
open BitYSetup (Installed σ)
open BitYBaseCalls (Coefficients)
open LateOpenedProbePayoff (Data)
open RoughFieldProbeComposition (Records)
open BitIntegerProbeCursor (recordForm)
open BitYBackend (Rate Cost)
open Filter

open BitYSetup (get form)
open BitYFamily (slot)
open LateOpenedAuxiliaryRows (index) in
noncomputable def srcIndex {k N n m : ℕ} [NeZero N] (D : Data k N n m)
    (i : Fin (LateUniformOpenedProbes.auxiliaryDraws D.aux).length) :=
  LateOpenedAuxiliaryRows.index D.aux i

noncomputable def pick :=
  ((T.arg.mk T.nil.literal).lam.app ((((((((YPrograms.code.LateOpenedAuxiliaryRows.index.app
    (index 7)).app (index 6)).app (index 4)).app (sizeCode.app (index 6))).app
    T.nil.literal).app T.nil.literal).app ((index 0).snd.snd.snd.snd.snd.snd.snd.fst.lam.app
    (index 2))).app (index 0)))
noncomputable def aux := T.app (index 1) pick

theorem aux_eq : YPrograms.code.BitDenseSeededWatchdog.auxForm = curry 8 aux := rfl

namespace Request

variable {k N : ℕ} (q : Request k N)
noncomputable def fieldEnv (ρ : T) :=
  put [num k,num N,num q.n,num q.m,.nil,q.g,.pair form q.payload]
    YPrograms.code.BitDenseSeededWatchdog.auxForm ρ

noncomputable def auxPrice :=
  BitYSetup.cost N q.n q.m N.size (250*(N.size+1)^2) + 38*N.size+500+250*(N.size+1)^2

theorem forms (ρ : T) :
    let _ := q.nz
    BitYPublic.Forms (BitDenseSeededWatchdog.auxForm q.D (recordForm q.p q.size))
      (.pair BitYResume.aux (q.fieldEnv ρ)) q.auxPrice := by
  intro inst i
  let j := srcIndex q.D i
  let e := push (num i.val) BitYResume.aux (q.fieldEnv ρ)
  have sz := BitYPre.size_apply (idx 6 (num N) (env:=e) rfl)
  have hit : Within pick e (slot (some j)) (38*N.size+400) := by
    have d := idx 2 q.g (env:=e) rfl
    have a := idx 7 (num k) (env:=e) rfl
    have b := idx 6 (num N) (env:=e) rfl
    have c := idx 4 (num q.m) (env:=e) rfl
    have arg := idx 0 (num i.val) (env:=e) rfl
    exact (Within.app .lam (.app (.app (.app (.app (.app (.app (.app (.app .lam
      a .lam) b .lam) c .lam) sz .lam) .literal .lam) .literal .lam)
        (.app .lam d Within.arg.snd.snd.snd.snd.snd.snd.snd.fst) .lam) arg
        (.app (.app .lam .literal .lam) .arg .arg)) (.mk .arg .literal)).mono (by omega)
  obtain ⟨_,v,_,_,_,f,_,_,call⟩ := q.installed (some j)
  have table := idx 1 (.pair form q.payload) (env:=e) rfl
  refine ⟨v,_,Call.body (f.run table hit),?_,?_,?_⟩
  · rintro l _ rfl
    exact ⟨_,(call l).value,rfl⟩
  · unfold auxPrice
    omega
  · exact fun l => (call l).mono (Nat.le_add_left _ _)

end Request
end
end BitYResume
#print axioms BitYResume.aux_eq
#print axioms BitYResume.Request.forms
