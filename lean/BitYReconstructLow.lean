module

public import BitYSetupSample
public import BitYSetupResidue
public import BitYMetadataVector
public import BitYReconstructLists
public import BitYFlagData
public import LiteralPhysicalFieldData

@[expose] public section

/-! Tabulate the non-leading terms of the integral normalization and
evaluate its anchor. All terms use the same installed proposal. -/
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

namespace Low
def dim (s : Input) := s.n+2
def high (s : Input) := F s (Fin.last (s.n+2))
def entry (s : Input) (i : Fin (dim s)) := F s i.castSucc * (high s)^(s.n+1-i.val)
def values (s : Input) := List.ofFn (entry s)

theorem vec : Vec input weight values := by
  have len : Small weight dim := small_n.add (.const 2)
  refine Vec.ofFn (F:=entry) (arg_n.add (.const 2)) len ?_
  let p := fun u : Index dim => u.1
  have e := elemBase input dim weight
  have j := elemI input len
  have c := sample p e (fun u=>u.2.castSucc) j
  have d := ((arg_n.bind p e).add (.const 1)).sub j
  have z : Small (fun u => weight (p u)) (fun u => (p u).n+1-u.2.val) :=
    ((small_n.pull p).add (.const 1)).mono (fun _ => Nat.sub_le _ _)
  exact c.mul ((lead.bind p e).pow d z)

def anchor (s : Input) : ZMod s.N :=
  (high s : ZMod s.N) * PublicAnchorGuards.point s.N s.r s.Q

theorem point : R input weight Input.N anchor :=
  modulus.mul (modulus.cast lead)
    (modulus.mul (modulus.cast (BitYMetadata.cast arg_r)) (modulus.inv (modulus.cast (BitYMetadata.cast arg_Q))))

def output (s : Input) :=
  T.pair (wordTree (values s)) (.pair (integer (high s)) (residue s.N (anchor s)))

theorem fast : Fast input weight output := by
  have w : Fast input weight (fun s => wordTree (values s)) :=
    vec.fast.output_eq fun s => list_rep_eq (R:=RI) (fun _ _ h=>h) (vector_rel (values s))
  exact w.pair (lead.fast.pair point)

theorem sizes : ∃ m, ∀ s, let B := (weight s+2)^m
    (high s).natAbs.size ≤ B ∧ (values s).length ≤ B ∧ ∀ a ∈ values s, a.natAbs.size ≤ B := by
  obtain ⟨b,h,l⟩ := vec.width
  obtain ⟨m,c⟩ := (lead.width.max vec.length).max h
  refine ⟨m,fun s => ?_⟩
  obtain ⟨ab,bc⟩ := max_le_iff.mp (c s)
  exact ⟨(max_le_iff.mp ab).1,(max_le_iff.mp ab).2,fun a ha => (l s a ha).trans bc⟩

end Low
end BitYReconstruct
#print axioms BitYReconstruct.Low.fast
#print axioms BitYReconstruct.Low.sizes
