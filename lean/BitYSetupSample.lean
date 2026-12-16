module

public import BitYSetupTape

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 230000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field
open BitYFeasible BitYPre
open BitYMetadata (Signed)
open MainParentChildIncidences (tapeForm)
namespace Guard


def coord (d : ℕ) (xs : List (Option ℤ)) (i : ℕ) : ℤ :=
  if i+1≤d then read xs i else 0

theorem listed (xs : List (Option ℤ)) (i d : ℕ) :
    FifthIncoming.drawCoordinate
      (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)) i = coord d xs i := by
  unfold FifthIncoming.drawCoordinate VectorCoefficientLaw.listed coord
  rw [List.getElem?_ofFn]
  by_cases hi : i<d
  · rw [dite_eq_left hi,ite_eq_left (show i+1≤d from hi)]
    rfl
  rw [dite_eq_right hi,ite_eq_right (show ¬ i+1≤d from hi)]
  rfl

theorem formula (s : Input) (j : Fin (count s)) :
    F s j = s.f j + 2*((s.Q:ℤ)*(if j.val=0 then 0 else coord (s.n+2) s.xs (j.val-1))-
      (s.r:ℤ)*coord (s.n+2) s.xs j.val) := by
  simp only [F,tapeForm,FifthIncoming.sampledForm,listed]

variable {U : Type} {e : U → T} {i : U → ℕ}
  (r : U → Input) (b : Fast e (fun u => weight (r u)) (fun u => input (r u)))

include b
theorem read_coord (j : Num e (fun u => weight (r u)) i) (hi : Small (fun u => weight (r u)) i) :
    Signed e (fun u => weight (r u)) (fun u => coord ((r u).n+2) (r u).xs (i u)) :=
  Signed.branch (j.add (.const 1)) ((arg_n.bind r b).add (.const 2))
    (draw r b j hi) (.const 0)

theorem sample (j : ∀ u, Fin (count (r u)))
    (idx : Num e (fun u => weight (r u)) (fun u => (j u).val)) :
    Signed e (fun u => weight (r u)) (fun u => F (r u) (j u)) := by
  have hi := (small.pull r).mono (g:=fun u => (j u).val) (fun u => (j u).isLt.le)
  have a := read_coord r b idx hi
  have d := read_coord r b (idx.sub (.const 1)) (hi.mono (fun _ => Nat.sub_le _ _))
  have x := (BitYMetadata.cast (arg_Q.bind r b)).mul
    (Signed.ifeq idx (.const 0) (.const 0) d)
  have y := (BitYMetadata.cast (arg_r.bind r b)).mul a
  exact ((base r b j idx).add ((Signed.const 2).mul (x.sub y))).eq
    (fun u => (formula (r u) (j u)).symm)
omit b

theorem fields : Signed (rowIn input count) (fun u => weight u.1) (fun u => F u.1 u.2) := by
  have v : Fast (rowIn input count) (fun u => weight u.1)
      (fun u => .pair (input u.1) (num u.2.val)) := .input
  exact sample (fun u : Index count => u.1) v.left (fun u => u.2)
    (Num.of_small ((small.pull (fun u : Index count => u.1)).mono (fun u => u.2.isLt.le)) v.right)

def height (s : Input) := Finset.univ.sup fun j => (F s j).natAbs.size

theorem height_bound : Small weight height := by
  obtain ⟨d,e⟩ := fields.width
  exact ⟨d,fun s => Finset.sup_le fun i _ => e ⟨s,i⟩⟩

theorem fn_fast : Fast input weight (fun s => fn (F s)) :=
  (Fast.const fetch).pair (tabulate (n:=count) (fun s i => integer (F s i)) size small fields.fast)

theorem lead : Signed input weight (fun s => F s (Fin.last (s.n+2))) :=
  sample (fun s : Input => s) Fast.input (fun s => Fin.last (s.n+2)) (arg_n.add (.const 2))

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.fn_fast
