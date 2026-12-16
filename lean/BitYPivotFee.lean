module

public import BitYPivotSchedule

@[expose] public section

/-! The charge chosen by the integer-schedule pivot preparer is
subexponential on every actual field family and retained ledger. -/
namespace BitYPivot
open Filter
open BitYBackend (Rate)
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm auxForm localWidth unitFee)
open BitPublicPivotCursor (draws auxSlot memo)
open BitAuxiliaryNumberSchedule (mount)
open LateAuxiliarySchedule (base fieldDegree)
open FifthWindowCase (mainDegree)
open NativePhysicalPrepared (Returned)
open BitYSparse (Small auxBits)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

structure Request (k N : ℕ) where
  [nz : NeZero N]
  n : ℕ
  m : ℕ
  dn : n+2=mainDegree N
  dm : m+2=fieldDegree k N
  D : Data k N n m
  out : D.Probes
  rh : RiemannHypothesis
  grh : CharacterAbel.GRH
  a : FieldSlot N.size→ProbeNumbers
  known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N)
  form : SourceForm D
  same : ∀i,form i=auxForm D i
  log : Returned (Raw (k:=k) (N:=N))
  seen : ∃ pos bits shared obs kept scalars middle,
    BitPrivatePaidPublic.capture D a rh grh pos bits =
      (some (shared,.returned obs kept .rows scalars),middle) ∧
    readSlotsWith k N kept=some log

theorem max_le_bound (xs : List ℕ) (v w : ℕ) (start : v≤w) (each : ∀ x∈xs,x≤w) :
    xs.foldl max v ≤ w := by
  induction xs generalizing v with
  | nil => exact start
  | cons x xs ih =>
    exact ih _ (max_le start (each _ List.mem_cons_self)) (fun _ m=>each _ (List.mem_cons_of_mem _ m))

namespace Request
variable {k N : ℕ}
def fee (x : Request k N) := letI := x.nz; unitFee x.D x.a (mount k N) (memo x.form)
def size (x : Request k N) := letI := x.nz; localWidth x.D x.a (mount k N) (memo x.form)
def fields (x : Request k N) := letI := x.nz; (draws x.D).length

theorem fields_eq (x : Request k N) : x.fields=N.size := List.length_ofFn

variable (late : 15≤k)
include late

theorem width : Rate 0 (fun N (x : Request k N)=>x.size) := by
  have c := Rate.c (X:=Request k)
  have s := Rate.bits (X:=Request k)
  have i := (inverse_rate late (Request k)).size
  have fw := (s.add (s.pow 3)).add (c 1)
  have sw := (s.add (Rate.small (aux_small k))).add (c 1)
  have t := (((s.add (s.add (c 3))).add fw).add sw).add s
  have top := (((t.add s).add i).add (c ((k+1)^2))).add (c 1)
  have dk := (LateAuxiliaryExecutionArithmetic.auxDegree (by omega : 12≤k)).1
  refine top.mono ?_
  filter_upwards [parameters late,BitYSparse.geometry_data late,
    NativeProbeActualMetadata.degree_half_eventually dk.le] with N limits g du
  intro x
  let _ := x.nz
  have m : x.m≤N.size := by
    have d : 2*(x.m+2)≤N.size := by rw [x.dm]; exact du
    omega
  have height := Nat.size_le_size limits.1
  have cut := Nat.size_le_size limits.2.1
  have len := (Nat.le_succ _).trans (BitAuxiliaryQuotation.depth k N)
  unfold size localWidth
  rw [BitPublicPivotCursor.memo_value]
  dsimp only
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (Nat.add_le_add_right m _) _) ?_) ?_) height) cut) _) len) _
  · apply max_le_bound _ _ _ (Nat.le_add_left _ _)
    intro y hy
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hy
    obtain ⟨dh,co⟩ := g _ _ x.dn x.dm x.D (auxSlot x.D j)
    rcases List.mem_append.mp mem with f|b
    · obtain ⟨l,rfl⟩ := List.mem_ofFn.mp f
      rw [x.same]
      exact (Nat.size_le_size (co l)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · obtain rfl := List.mem_singleton.mp b
      have d := (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans dh
      have h := Nat.size_le_size (NativeProbeDeterminantHeight.native_D_size
        (x.D.P (auxSlot x.D j)) x.D.large d co)
      rw [Nat.size_pow] at h
      rw [x.known,(RoughReachedSetupData.numbers_exact _ _).1]
      exact h.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  · apply max_le_bound _ _ _ (Nat.le_add_left _ _)
    intro y hy
    obtain ⟨R,hr,rfl⟩ := List.mem_map.mp hy
    obtain ⟨a,b,c⟩ := limits.2.2 ⟨R,hr⟩
    have l : N.size≤N.size+auxBits k N+1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
    exact max_le ((Nat.size_le_size a).trans l)
      (max_le (c.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))) ((Nat.size_le_size b).trans l))

theorem fee_rate : Rate 0 (fun N (x : Request k N)=>x.fee) := by
  have c := Rate.c (X:=Request k)
  have f := c (1048576*(NativeLiteralPrimeTest.constant+1)*(8+NativeLiteralPrimeTest.constant.size)^2)
  have s := Rate.bits (X:=Request k)
  refine ((f.left (((width late).add (c 1)).pow 16)).left
    ((s.add (c 2)).pow ((k+1)^2+3))).mono (Eventually.of_forall ?_)
  intro N x
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<N.size+2)
    (Nat.add_le_add_right ((Nat.le_succ _).trans (BitAuxiliaryQuotation.depth k N)) 3))

end Request
end BitYPivot
set_option linter.hashCommand false in
#print axioms BitYPivot.Request.fee_rate
