module

public import BitYProbeCountRootSpec
public import BitYProbeCountPick

@[expose] public section

namespace BitYProbeCount.Ticket
open BitXCode BitYCost BitYFeasible BitYPre
open NativeSampledPolynomial (ofForm)
open SignedCertificates (Probe)
open BitProbeDensePaid (orderCharge)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def repr (s : Ticket) (z : Probe (ofForm s.F)) := packProbe (num z.p) (num z.r.val)
def selection (s : Ticket) := NativeProbeLiteralProposal.index s.X s.d s.b s.tape.2.1

theorem list_pick (s : Ticket) (l : List (Probe (ofForm s.F))) (good : ∀ z ∈ l, z.p=s.p)
    (i : ℕ) :
    maybe (s.repr) l[i]? =
      maybe (fun a => packProbe (num s.p) (num a)) (l.map (fun z => z.r.val))[i]? := by
  rw [List.getElem?_map]
  cases eq : l[i]? with
  | none => rfl
  | some x =>
    have h := good x (List.mem_of_getElem? eq)
    simp only [maybe,repr,h,Option.map_some]

namespace Prime
variable (v : Prime)

def picked := v.outcome.1.bind fun l => v.val.selection.bind (fun i => l[i.val]?)
def tag := maybe v.val.repr v.picked
abbrev Hit := {v : Prime // v.field.1.isSome=true}
def rs (u : Hit) := u.val.field.1.get u.property
def order (u : Hit) := ((rs u).map ZMod.val).insertionSort (· ≤ ·)
def hw (u : Hit) := u.val.w
def he (u : Hit) := u.val.src
theorem seen (u : Hit) : u.val.field.1 = some (rs u) := (Option.some_get u.property).symm

theorem roots_read : DW he hw (fun u => u.val.val.p) rs := by
  refine ⟨(sd.pull (fun u : Hit => u.val.val)).mono (fun u => field_length _ (seen u)),?_⟩
  refine (fstFast (field_exec.1.pull (fun u : Hit => u.val))).output_eq fun u => ?_
  simp only [Function.comp_apply,seen]
  rfl

theorem sorted_read : Fast he hw (fun u => valuesTree (order u)) := by
  have src : Fast he hw (fun u => valuesTree ((rs u).map ZMod.val)) :=
    roots_read.fast.output_eq (fun u => valTree u.val.property.pos _)
  refine sorted src (roots_read.len.mono (fun _ => List.length_map _ |>.le))
    (sizeP.pull (fun u : Hit => u.val.val)) ?_
  intro u x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact residue_width u.val.property.pos a

theorem tag_hit : Fast he hw (fun u => u.val.tag) := by
  let r := fun u : Hit => u.val.val
  have pr : Num he hw (fun u => u.val.val.p) :=
    ⟨sizeP.pull r,candidate.fast.pull r⟩
  have idx : Fast he hw (fun u => maybe (fun i : Fin u.val.val.d => num i.val)
      u.val.val.selection) := select.pull r
  have got := pick_exec pr sorted_read (sd.pull r) idx
  refine got.output_eq fun u => ?_
  obtain ⟨l,h,ok,sorted⟩ := complete _ (seen u)
  unfold tag picked order
  rw [h]
  dsimp only [Option.bind_some]
  cases u.val.val.selection with
  | none => rfl
  | some i =>
    exact (congrArg (fun a : List ℕ => maybe (fun r => packProbe (num u.val.val.p) (num r))
      a[i.val]?) sorted.symm).trans (list_pick _ _ ok i.val).symm

theorem fee_hit : Num he hw (fun u => u.val.outcome.2) := by
  let r := fun u : Hit => u.val
  have fee := field_exec.2.bind r (Fast.input (e:=he))
  have cnt := (roots_read.length.add (.const 1)).power 2
  have cycles := (b'.bind r (Fast.input (e:=he))).add (.const 1)
  refine (fee.add ((Num.const 128).mul (cnt.add cycles))).eq fun u => ?_
  obtain ⟨_,h,_⟩ := complete _ (seen u)
  rw [h]
  rfl

theorem selected : Fast src w tag ∧ Num src w (fun v => v.outcome.2) := by
  have b := tagFast field_exec.1
  have both : Fast src w (fun v => .pair v.tag (num v.outcome.2)) := by
    apply Fast.split b
    · exact tag_hit.pair fee_hit.fast
    let r := fun u : {v : Prime // v.field.1.isSome=false} => u.val
    refine (((Fast.const .nil).pair (field_exec.2.add (.const 1)).fast).pull r).output_eq fun u => ?_
    have empty : u.val.field.1=none := by simpa using u.property
    unfold tag picked
    rw [depleted _ empty]
    rfl
  have lim := (sd.pull (fun v : Prime => v.val)).add (.const 1)
  have extra := (Small.const 128).mul ((lim.pow 2).add
    ((sb.pull (fun v : Prime => v.val)).add (.const 1)))
  obtain ⟨j,hj⟩ := field_exec.2.width
  have hi : Small w (fun v => v.field.2.size) := ⟨j,hj⟩
  have ub : Small w (fun v => v.outcome.2.size) := by
    refine ((hi.max (extra.add (.const 1)).bits).add (.const 1)).mono ?_
    intro v
    have cap : v.outcome.2 ≤ v.field.2+(128*((v.val.d+1)^2+(v.val.b+1))+1) := by
      cases h : v.field.1 with
      | none => rw [depleted _ h]; dsimp; omega
      | some a =>
        obtain ⟨_,q,_⟩ := complete _ h
        rw [q]
        dsimp only [orderCharge]
        have := field_length _ h
        apply Nat.add_le_add_left
        apply le_trans _ (Nat.le_succ _)
        gcongr
    exact (Nat.size_le_size cap).trans (BitYArithmetic.size_add _ _)
  exact ⟨both.left,ub,both.right⟩

end Prime
end BitYProbeCount.Ticket
#print axioms BitYProbeCount.Ticket.Prime.selected
