module

public import BitYFlagReports
import all BitPublicPivotCursor

@[expose] public section

/-! The arguments passed to both report closures and the width of their
combined debit are small on the decoded path. This includes a report
which will take the out-of-range branch. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitYFlagTrial (width once_width ReachedVisits)
open FifthIncoming (fieldPrimes offsets)
open BitYFlagPublic (Visit)
open BitYFlagPhysical (auxPrice)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
variable {C : Context} {R : Frame} {m : Mode} {child : Child C.N} {u g : T}
  {W K L H N : ℕ}

open BitYPublic.Transaction (Request Run)
open BitPrivatePointInput (rawTest)
open BitAuxiliaryPaidTrial (divide)
open BitYArithmetic (size_mul)
variable {X : ℕ → Type} {M : ℕ}

def coord (M : ℕ) := (M+2)^Classical.choose Run.coordinates
def extent (M : ℕ) :=
  let c := coord M
  c + (M+c) + (M+(M*c+1)+(M*c+1)+(M+1))

theorem extent_rate {m : Cost X} (h : Rate 0 m) :
    Rate 0 (fun N x=>extent (m N x)) := by
  have c := (h.add (Rate.c 2)).pow (Classical.choose Run.coordinates)
  have d := (h.left c).add (Rate.c 1)
  exact (c.add (h.add c)).add (((h.add d).add d).add (h.add (Rate.c 1)))

theorem divide_shrinks (q x : ℕ) : (divide q x).size≤x.size := by
  apply Nat.size_le_size
  unfold divide
  split
  · exact Nat.div_le_self _ _
  · exact Nat.zero_le _

def ReportReady (p : Request) (v : ℕ×ℕ) (bits : List Bool) (M : ℕ) :=
  p.y≤p.N ∧ p.Y≤p.N ∧ p.fee=0 ∧
    p.m.prime.size≤M ∧ v.1.size+v.2.size+(p.rat v).size+(p.alg v).size≤extent M ∧
    (p.stage v bits).1.size≤M ∧ (p.answer bits).2=(p.stage v bits).2

theorem argument_room (p : Request) (v : ℕ×ℕ) (bits : List Bool)
    (hit : p.out.1=some v) (ok : rawTest v = true)
    (base : p.y≤p.N) (child : p.Y≤p.N) (fee : p.fee=0)
    (prime : p.m.prime.size≤M) (degree : p.d≤M)
    (coef : ∀ l : Fin (p.d+1), Call p.v (num l.val) (integer (p.F l)) K)
    (field : ∀ l, (p.F l).natAbs.size ≤ M)
    (lim : Floor.Strip.size p.s + p.rank.size + p.fee.size + p.N.size + (p.answer bits).1.size ≤ M) :
    ReportReady p v bits M := by
  refine ⟨base,child,fee,prime,?_,?_⟩
  · have c : v.1.size+v.2.size≤coord M :=
      (Classical.choose_spec Run.coordinates ⟨p,bits,v,hit⟩).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right lim 2) _)
    have r : p.s.r.size≤M := by unfold Floor.Strip.size at lim; omega
    have x : v.1.size≤coord M := by omega
    have y : v.2.size≤coord M := by omega
    have rat : (p.rat v).size≤M+coord M :=
      (divide_shrinks _ _).trans ((Nat.size_le_size (Nat.sub_le _ _)).trans
        ((size_mul _ _).trans (Nat.add_le_add r y)))
    let a : Norm.Input := ⟨p.d,p.F,p.v,M,K,v.1,v.2,coef,field⟩
    have n := Norm.width a (a.d+1) le_rfl
    rw [Norm.answer] at n
    have alg : (p.alg v).size≤M+(M*coord M+1)+(M*coord M+1)+(M+1) := by
      apply (divide_shrinks p.m.parent (BitPrivateInternalInput.norm p.F v)).trans
      apply n.trans
      change M+(p.d*v.1.size+1)+(p.d*v.2.size+1)+(p.d+1)≤_
      gcongr
    exact Nat.add_le_add (Nat.add_le_add c rat) alg
  · have eq : p.atPoint v bits=(p.fee+(p.stage v bits).1,(p.stage v bits).2) := by
      unfold Request.atPoint BitAuxiliaryPaidPoint.point BitAuxiliaryPaidPoint.extra
      rw [ite_eq_left ok]
      rfl
    have rel : p.selected bits=p.atPoint v bits := by
      unfold Request.selected
      rw [hit]
    have f := selected_le p bits
    rw [rel,eq] at f
    have d : (p.answer bits).1.size≤M := by omega
    refine ⟨(Nat.size_le_size ((Nat.le_add_left _ _).trans f)).trans d,?_⟩
    change (p.selected bits).2=_
    rw [rel,eq]

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.argument_room
