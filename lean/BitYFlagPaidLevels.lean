module

public import BitYFlagPaidRate
public import BitYFlagAcceptRate
public import BitYPivotSource

@[expose] public section

/-! Both reported targets in a frame, including the largest target fee
over the reached suffix. The common cost has zero rate. -/
namespace BitYFlagPaid
open BitYPivot (levels high high_le le_high)
open BitAuxiliaryNumberSchedule (Frame mount)
open BitYBackend (Cost Rate)
open Filter
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000
noncomputable section
variable {k N : ℕ} {X : ℕ → Type}

def childMax (k N : ℕ) := high ((levels k N).map fun r=>full N 0 r.child)
def firstPay (k N : ℕ) := full N 0 (mount k N).base
def checks (N : ℕ) := BitYFlagAccept.limit (3*N.size+1)
def both (k N M L : ℕ) :=
  firstPay k N+childMax k N+2*checks N+200*M+L+6000

theorem child_le {r : Frame} (mem : r∈levels k N) :
    full N 0 r.child≤childMax k N :=
  le_high _ _ (List.mem_map.mpr ⟨r,mem,rfl⟩)

theorem max_rate (late : 15≤k) (X : ℕ→Type) :
    Rate 0 (fun N (_ : X N)=>childMax k N) := by
  refine ⟨le_rfl,fun η pos=>?_⟩
  filter_upwards [(child_rate late).bound η pos] with N bound
  intro x
  apply Nat.le_floor_iff (Real.exp_pos _).le |>.mp
  apply high_le
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact Nat.le_floor (bound ⟨r,hr⟩)

theorem both_rate (late : 15≤k) {M L : Cost X} (m : Rate 0 M) (l : Rate 0 L) :
    Rate 0 (fun N x=>both k N (M N x) (L N x)) := by
  have c := Rate.c (X:=X)
  have a := (base_rate late X).add (max_rate late X)
  have b := a.add ((c 2).left (BitYFlagAccept.report_rate X))
  exact ((b.add ((c 200).left m)).add l).add (c 6000)

end
end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.both_rate
