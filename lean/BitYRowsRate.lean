module

public import BitYRowsLink
public import BitYVisits

@[expose] public section

/-! On any successful call of the installed parser, the actual projected
records supply the uniform price used by the charged probe family. -/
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
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)

open Filter IntegerInputScales
open LateAuxiliarySchedule (fieldDegree)
open FifthWindowCase (mainDegree)


open BitYVisits (unique reached)

def Produced (k N n m : ℕ) [NeZero N] (p : Records n m) (r : T) : Prop :=
  ∃ (test : ℕ → Bool) (S : Seed N n (M N)) (U : Seed N m (fieldHeight k N))
      (bits tail : List Bool) (ρ a b c d e f g h i v : T),
    Realizes RN k a ρ ∧ Realizes RN N b ρ ∧ Realizes RN n c ρ ∧ Realizes RN m d ρ ∧
    Realizes (BitXCode.Erased (NeZero N)) (inferInstance : NeZero N) e ρ ∧
    Realizes (Arrow RN fun _ => RB) test f ρ ∧ Realizes (RSeed N n (M N)) S g ρ ∧
    Realizes (RSeed N m (fieldHeight k N)) U h ρ ∧ Realizes (RL RB) bits i ρ ∧
    Eval (.app (.app (.app (.app (.app (.app (.app (.app (.app
      YPrograms.code.BitNumericalSetupCursor.run a) b) c) d) e) f) g) h) i) ρ v ∧
    RoughSourcedProbeCursor.initial (k:=k) test S U bits = some (.row p,tail) ∧
    r = v.left.left.right.left

theorem produced {k N n m : ℕ} [NeZero N] {p : Records n m} {r : T}
    (receipt : Produced k N n m p r) : Assembled n m p r := by
  obtain ⟨test,S,U,bits,tail,ρ,a,b,c,d,e,f,g,h,i,v,ha,hb,hc,hd,he,hf,hg,hh,hi,run,out,rfl⟩ :=
    receipt
  obtain ⟨w,ev,rel⟩ := (((((((((strong ρ).app ha).app hb).app hc).app hd).app he).app hf).app hg).app hh).app hi
  have eq := (unique (reached run) (reached ev)).1
  subst v
  rw [BitNumericalSetupCursor.run_eq test S U (NeZero.pos N) bits,out] at rel
  obtain ⟨_,rfl,x,y,rfl,hx,_⟩ := rel
  exact hx.2.1

theorem produced_rate
    {k : ℕ} (late : 15≤k) (C p₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (p : Records n m) (size : p.2.length=N.size)
      (same : ∀ i, recordForm p size i=(D.P i).form) (aux : ∃ fs,D.auxResult=.row fs)
      (next : Runtime D (Option (Factor N) × List Bool))
      (ok : Correct) (A : ℕ) (bits : List Bool) (r t ρ : T) (B : ℕ),
      A ≤ C*(N.size+1)^p₀ →
      Layout N n m r A bits t ρ →
      Produced k N n m p r →
      Continue size same aux next ok A bits r t B →
      ∃ v z, Within body ρ v (z+(N.size+2)^BitYSeed.exp sizeFast+1000+B) ∧
        RCharge N (post (probed size same ok A bits) (runNext size same aux next)) v ∧
        (z:ℝ) ≤ Real.exp ((1/2)*H N) := by

  have late' : 12 ≤ k := by omega
  filter_upwards [rate rfl late C p₀ 250 2,
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le]
    with N done dm da
  intro inst n m dn du D p size same aux next ok A bits r t ρ B addr layout receipt tail
  change 2*mainDegree N≤N.size at dm
  change 2*fieldDegree k N≤N.size at da
  have h := assembled (b:=N.size) (n:=n) (m:=m) (by omega) (by omega) (produced receipt)
  exact done n m dn du D p size same aux next ok A bits r t ρ B addr layout h.2 tail

end
end BitYSetup
#print axioms BitYSetup.produced_rate
