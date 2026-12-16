module

public import Batteries.Tactic.OpenPrivate
public import BitSeedSelection
public import MainPrivateScreenScan
import all BitSeedSelection

@[expose] public section

/-! Astra 6.2. The routed window decisions on a reached verified
factor use only integer bit lengths and rational rounding. -/
namespace BitPrivateBandTest
open BitSeedSelection.IntegerSchedule
open FifthOwnRationalPopulation (normTargetBits)
open MainPrivateScreenReports (State)
open private mainLevel_eq ceilCast from BitSeedSelection

def tag (N : ℕ) (j : Fin 5) := (j.val+1)^2*mainTop N/36
def share (j : Fin 5) : ℚ := ((j.val+1:ℕ):ℚ)^2/55
def quota (N : ℕ) (j : Fin 5) :=
  ⌈(1+1/(N.size.size:ℚ))*share j*(normTargetBits N:ℚ)/(tag N j:ℚ)⌉₊
def middle (N : ℕ) (j : Fin 5) := ⌊share j*(normTargetBits N:ℚ)/(quota N j:ℚ)⌋₊
def width (N : ℕ) (j : Fin 5) := tag N j/(N.size.size)^2
def member (N : ℕ) (j : Fin 5) (p : ℕ) : Bool :=
  let e := Nat.clog 2 p
  decide (middle N j-width N j≤e ∧ e≤middle N j+width N j)

theorem tag_eq {N : ℕ} (pos : 0<N) (j : Fin 5) : tag N j=MainRoutedSchedule.tagBits N j := by
  have top : mainTop N=FifthWindowCase.topBits N := mainLevel_eq pos 0
  simp only [tag,MainRoutedSchedule.tagBits,top]

theorem quota_eq {N : ℕ} (pos : 0<N) (j : Fin 5) : quota N j=MainRoutedSchedule.count N j := by
  unfold quota MainRoutedSchedule.count
  rw [←ceilCast]
  push_cast
  simp [share,MainRoutedSchedule.mass,tag_eq pos]

private theorem floor_cast {x : ℚ} (positive : 0≤x) : ⌊(x:ℝ)⌋₊=⌊x⌋₊ := by
  apply le_antisymm
  · apply Nat.le_floor
    exact_mod_cast Nat.floor_le (show 0≤(x:ℝ) by exact_mod_cast positive)
  · apply Nat.le_floor
    exact_mod_cast Nat.floor_le positive

theorem middle_eq {N : ℕ} (pos : 0<N) (j : Fin 5) : middle N j=MainRoutedSchedule.centre N j := by
  unfold middle MainRoutedSchedule.centre
  have nonneg : 0≤share j*(normTargetBits N:ℚ)/(quota N j:ℚ) := by unfold share;positivity
  rw [←floor_cast nonneg]
  push_cast
  simp [share,MainRoutedSchedule.mass,quota_eq pos]

theorem member_iff {N p : ℕ} (pos : 0<N) (hp : p.Prime) (j : Fin 5) :
    member N j p=true ↔ MainRoutedSchedule.Tagged N j p := by
  have wh : width N j=MainRoutedSchedule.radius N j := by simp [width,MainRoutedSchedule.radius,tag_eq pos]
  simp only [member,middle_eq pos,wh,decide_eq_true_eq]
  constructor
  · intro bounds
    refine ⟨hp,Nat.clog 2 p,Finset.mem_Icc.mpr bounds,Finset.mem_Ioc.mpr ?_⟩
    exact ⟨Nat.pow_pred_clog_lt_self 2 hp.one_lt,Nat.le_pow_clog (by decide) _⟩
  · rintro ⟨_,s,hs,hr⟩
    obtain ⟨a,b⟩ := Finset.mem_Ioc.mp hr
    have upper := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr b
    have lower := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr a
    have same : Nat.clog 2 p=s := by omega
    rw [same]
    exact Finset.mem_Icc.mp hs

def distinct {a : ℕ} (N : ℕ) (j : Fin 5) (s : State a) : Finset ℕ :=
  (s.factors.map Prod.fst).toFinset.filter (fun p=>member N j p=true)

def passes {a : ℕ} (N : ℕ) (j : Fin 5) (s : State a) : Bool :=
  decide (quota N j≤(distinct N j s).card)

theorem passes_iff {N a : ℕ} (pos : 0<N) (j : Fin 5) (s : State a) :
    passes N j s=true ↔ MainPrivateScreenReports.passes N j s := by
  have words : distinct N j s=MainPrivateScreenReports.windowPrimes N j s := by
    ext p
    simp only [distinct,MainPrivateScreenReports.windowPrimes,MainPrivateScreenReports.State.primes,
      Finset.mem_filter,List.mem_toFinset]
    constructor
    · rintro ⟨h,t⟩
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
      exact ⟨h,(member_iff pos (eq ▸ (s.valid q hq).1) j).mp t⟩
    · rintro ⟨h,t⟩
      exact ⟨h,(member_iff pos t.1 j).mpr t⟩
  simp only [passes,decide_eq_true_eq,quota_eq pos,words,MainPrivateScreenReports.passes]

def ready {a : ℕ} (N : ℕ) (s : State a) : Bool :=
  decide (SmallPart.value s.factors=a) &&
    s.factors.all (fun q=>decide (∃ j : Fin 5,member N j q.1=true))

theorem ready_iff {N a : ℕ} (pos : 0<N) (s : State a) :
    ready N s=true ↔ MainPrivateScreenReports.launchable N s := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    MainPrivateScreenReports.launchable,MainPrivateScreenReports.State.primes,List.mem_toFinset]
  constructor
  · rintro ⟨value,all⟩
    refine ⟨value,?_⟩
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj⟩ := all q hq
    exact ⟨j,(member_iff pos (s.valid q hq).1 j).mp hj⟩
  · rintro ⟨value,all⟩
    refine ⟨value,?_⟩
    intro q hq
    obtain ⟨j,hj⟩ := all q.1 (List.mem_map_of_mem (f := Prod.fst) hq)
    exact ⟨j,(member_iff pos (s.valid q hq).1 j).mpr hj⟩

end BitPrivateBandTest
