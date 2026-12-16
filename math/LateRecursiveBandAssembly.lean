module

public import LateInternalPhysicalBandEvent
public import LateInternalPhysicalOwnPrice
public import LateRecursiveNumerical

@[expose] public section

/-! Astra 6.2. One complete native limiting internal level, with exact carry for labels that skip it. -/
noncomputable section
namespace LateRecursiveBandAssembly
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape
open LateInternalProfile LateInternalGeometry LateInternalPhysicalExchange
open LateInternalPhysicalBandEvent LateRecursiveAccounting MainPrintedCapPartition
open MainPrivateGenusLimit (Rough)
open FifthIncomingPublic (BaseFamily markedMean)
open scoped Classical Topology BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
local instance {P : ℕ} (p : Parent P) : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩

def intrinsic : Intrinsic := fun p _ _ _ _=>NumericalPrimeBands.bad p

def extend {k N n : ℕ} (e : ℕ) (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : Bad k N) : Bad k N := fun p=>
  letI : NeZero p.val := ⟨(incomingData p).1.ne_zero⟩
  if p.val≤2^cut k N e then bad p else failure e large bad intrinsic f

def factor : ℝ := 4/LateInternalPhysicalParent.constant

theorem factorNonneg : 0≤factor := div_nonneg (by norm_num) LateInternalPhysicalParent.constantPos.le

def inherited (N : ℕ) (e : ℝ) (harmonic : ℝ) :=
  factor*(D N)^(23:ℝ)*(3*e+6*sqrt (LateInternalPhysicalExchangePrice.errorRate N)*harmonic)

theorem piece {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,let e:=levelBits k N (j+1)
    ∀[NeZero N],Odd N → Rough N → ∀a∈Ico (cut k N e) e,
    ∀n,n+2=mainDegree N → ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) b) (large : 64≤N.size),0<envSize (M N) → ∀bad : Bad k N,
    let u:=originalSampler k N large
    let P:=MainNativeBandCalibration.parentBand a
    (∑p∈P,label u F.form (extend e large F.form bad) p) ≤
    (∑p∈P,(label u F.form (LateRecursiveNumerical.numerical (k:=k) (N:=N)) p+
      LateInternalPhysicalOwnPrice.directRate N/(p:ℝ)))+
    inherited N (total (cut k N e) u F.form bad) (1+log ((2^cut k N e:ℕ):ℝ)) := by
  filter_upwards [LateInternalPhysicalBandEvent.original late rh grh,LateInternalPhysicalOwnPrice.marked late rh grh,
    LateInternalDepths.all late,reserveReady late,geometry] with N exchange own levels ready geom
  intro j e nz odd rough a ha n dn b irr mon bd F large env bad u P
  have ok:=levels j
  have drops:=stepDrop late ready.1 ok.1 ready.2.1
  have bot : 2^cut k N e≤2^a:=Nat.pow_le_pow_right (by decide) (mem_Ico.mp ha).1
  have top : 2*2^a≤2^e:=by rw [mul_comm,←pow_succ];exact Nat.pow_le_pow_right (by decide) (mem_Ico.mp ha).2
  have baseLe : 2^lower k N≤2^a:=(Nat.pow_le_pow_right (by decide) drops.1).trans bot
  have childLe:=drops.2.1.trans ok.2
  have all:=exchange j odd rough (2^a) bot top n dn irr mon bd F large env bad intrinsic
  have toSum (g : ℕ→ℝ) : (∑p∈P,g p)=∑p : Parent (2^a),g p.val := by
    rw [show (univ : Finset (Parent (2^a)))=P.attach from univ_eq_attach _]
    exact (sum_attach P g).symm
  rw [toSum,toSum]
  have left (p : Parent (2^a)) :
      label u F.form (extend e large F.form bad) p.val=markedMean (q:=p.val) u (M N) F.form
        (fun Q r s xs=>if failure e large bad intrinsic F.form Q r s xs then 1/(p.val:ℝ) else 0) := by
    let l:=p.incoming (k:=k) (N:=N) ok baseLe top
    have hp : p.val∈pool k N:=l.property
    have bigger:=bot.trans_lt (parentInterval p).1
    letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
    calc
      _ = MainPrintedDirectFailure.mass (p:=p.val) u (M N) F.form (failure (p:=p.val) e large bad intrinsic F.form) := by
        simp only [label,dif_pos hp,extend,if_neg (not_le_of_gt bigger)]
      _ = _ := (MainPrintedDirectFailure.weighted (p:=p.val) u (M N) F.form (failure (p:=p.val) e large bad intrinsic F.form)).symm
  have paid (p : Parent (2^a)) : markedMean (q:=p.val) u (M N) F.form
      (fun Q r s xs=>if ownFailure (k:=k) e large intrinsic F.form Q r s xs then 1/(p.val:ℝ) else 0)≤
      label u F.form (LateRecursiveNumerical.numerical (k:=k) (N:=N)) p.val+
        LateInternalPhysicalOwnPrice.directRate N/(p.val:ℝ) := by
    let l:=p.incoming (k:=k) (N:=N) ok baseLe top
    have hp : p.val∈pool k N:=l.property
    have ownAt:=own e ok odd rough l ((parentInterval p).2.trans top) n dn irr mon bd F large env intrinsic
    rw [MainPrintedDirectFailure.weighted (p:=p.val) u (M N) F.form (ownFailure (k:=k) e large intrinsic F.form)]
    simp only [label,dif_pos hp,MainPrintedDirectFailure.mass,←add_div]
    exact div_le_div_of_nonneg_right ownAt (Nat.cast_nonneg _)
  simp_rw [left]
  refine all.trans (add_le_add (sum_le_sum (fun p _=>paid p)) ?_)
  have child:=sumPrice childLe u F.form bad (LateInternalPhysicalExchangePrice.errorRate N) (zero_le_one.trans geom.1)
  exact (mul_le_mul_of_nonneg_left child factorNonneg).trans_eq (by unfold inherited factor;ring)

end LateRecursiveBandAssembly
set_option linter.hashCommand false in
#print axioms LateRecursiveBandAssembly.piece
