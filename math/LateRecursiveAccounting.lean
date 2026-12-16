module

public import LateInternalPhysicalExchange
public import LateRecursiveTerminal
public import MainPrintedCapPartition
public import MainPrintedDirectFailure

@[expose] public section

/-! Astra 6.2. Original reciprocal mass at every limiting main cutoff and exact carry of lower labels. -/
noncomputable section
namespace LateRecursiveAccounting
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open LateInternalGeometry LateInternalProfile NativeLateMainIncoming NativeLateMainSchedule
open LateInternalPhysicalExchange MainPrintedCapPartition
open scoped Classical Topology BigOperators
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def label {k N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Bad k N) (p : ℕ) : ℝ :=
  if hp : p∈pool k N then
    let q : Incoming k N:=⟨p,hp⟩
    letI : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩
    MainPrintedDirectFailure.mass (p:=q.val) u (M N) f (bad q)
  else 0

def total {k N n : ℕ} (e : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Bad k N) :=
  bandMass (lower k N) e (label u f bad)

theorem childrenEq {k N e : ℕ} (cap : cut k N e≤upper k N) :
    children k N e=PrimeCharacteristic.primes (2^lower k N) (2^cut k N e) := by
  have le:=Nat.pow_le_pow_right (n:=2) (by decide) cap
  ext q
  simp only [children,pool,PrimeCharacteristic.primes,mem_filter,mem_Ioc]
  change (((2^lower k N<q ∧ q≤2^upper k N) ∧ q.Prime) ∧ q≤2^cut k N e) ↔
    (2^lower k N<q ∧ q≤2^cut k N e) ∧ q.Prime
  exact ⟨fun h=>⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,fun h=>⟨⟨⟨h.1.1,h.1.2.trans le⟩,h.2⟩,h.1.2⟩⟩

theorem childSum {k N n e : ℕ} (cap : cut k N e≤upper k N) (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Bad k N) :
    (∑q : Child k N e,markedMean (q:=q.val) u (M N) f (fun Q r s xs=>if bad q.incoming Q r s xs then (1:ℝ) else 0)/(q.val:ℝ))=
      total (cut k N e) u f bad := by
  rw [total,bandMass,←childrenEq cap,←sum_attach (children k N e) (label u f bad)]
  rw [show (univ : Finset (Child k N e))=(children k N e).attach from univ_eq_attach _]
  apply sum_congr rfl
  intro q _
  simp only [label,dif_pos (mem_filter.mp q.property).1,MainPrintedDirectFailure.mass,Child.incoming]
  rfl

theorem harmonic (k N e : ℕ) :
    (∑q : Child k N e,(1:ℝ)/(q.val:ℝ))≤1+log (((2^cut k N e:ℕ):ℝ)) := by
  let Y:=2^cut k N e
  have sub : children k N e⊆Icc 1 Y := by
    intro p hp
    have g:=childData (⟨p,hp⟩ : Child k N e)
    exact mem_Icc.mpr ⟨g.1.pos,g.2.2⟩
  have bound:=harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at bound
  simp only [Rat.cast_inv,Rat.cast_natCast] at bound
  rw [show (univ : Finset (Child k N e))=(children k N e).attach from univ_eq_attach _,
    sum_attach (children k N e) (fun q : ℕ=>(1:ℝ)/q)]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun q _ _=>div_nonneg zero_le_one (Nat.cast_nonneg q))).trans
    (by simpa only [one_div] using bound)

theorem sumPrice {k N n e : ℕ} (cap : cut k N e≤upper k N) (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Bad k N) (η : ℝ) (d0 : 0≤D N) :
    (∑q : Child k N e,((D N)^(23:ℝ)/(q.val:ℝ))*(3*markedMean (q:=q.val) u (M N) f
      (fun Q r s xs=>if bad q.incoming Q r s xs then 1 else 0)+6*sqrt η))≤
    (D N)^(23:ℝ)*(3*total (cut k N e) u f bad+6*sqrt η*(1+log (((2^cut k N e:ℕ):ℝ)))) := by
  let c:=(D N)^(23:ℝ)
  let m:=fun q : Child k N e=>markedMean (q:=q.val) u (M N) f
    (fun Q r s xs=>if bad q.incoming Q r s xs then (1:ℝ) else 0)
  have term (q : Child k N e) : c/(q.val:ℝ)*(3*m q+6*sqrt η)=c*(3*(m q/q.val)+6*sqrt η*(1/q.val)) := by ring
  change (∑q : Child k N e,c/(q.val:ℝ)*(3*m q+6*sqrt η))≤_
  simp_rw [term]
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,show (∑q : Child k N e,m q/q.val)=_ from childSum cap u f bad]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (harmonic k N e)
    (mul_nonneg (by norm_num) (sqrt_nonneg _))) _) (rpow_nonneg d0 _)

theorem logs : ∀ᶠ N : ℕ in atTop,∀e : ℕ,e≤topBits N →
    (e:ℝ)≤(D N)^(3:ℝ) ∧ 1+log ((2^e:ℕ):ℝ)≤(D N)^(3:ℝ) := by
  filter_upwards [geometry,Dtop.eventually_ge_atTop 4,eventually_gt_atTop (0:ℕ)] with N geom d4 N0
  intro e height
  have bound : topBits N≤N.size := (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have d0:0≤D N:=zero_le_one.trans geom.1
  have size:=logSize N0
  have lN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geom.2.1).ne').symm
  rw [lN] at size
  have ll:=mul_le_mul_of_nonneg_left geom.2.2.2.2 d0
  have lo : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have eh : (e:ℝ)≤N.size:=Nat.cast_le.mpr (height.trans bound)
  have hb:=mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg e : (0:ℝ)≤e)
  have hd:=mul_le_mul_of_nonneg_right d4 (sq_nonneg (D N))
  have dc : 4≤(D N)^2 := by nlinarith only [d4,sq_nonneg (D N-2)]
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
  constructor <;> nlinarith only [size,eh,hb,ll,hd,dc]

end LateRecursiveAccounting
set_option linter.hashCommand false in
#print axioms LateRecursiveAccounting.sumPrice
set_option linter.hashCommand false in
#print axioms LateRecursiveAccounting.logs
