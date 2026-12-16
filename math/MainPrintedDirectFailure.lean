module

public import MainObservedHalfTail
public import MainPrintedCapPartition

@[expose] public section

/-! Astra 6.2. Total direct failure on every active parent octave,
retaining the exact marked mass of any additional intrinsic failure. -/
noncomputable section
namespace MainPrintedDirectFailure
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open MainSelectedBand MainNativeBandCalibration
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

abbrev P (k : ℕ) := {p : ℕ // p∈parentBand k}

def own {N n e p : ℕ} [NeZero p] (θ : ℝ) (A : BaseFamily N n)
    (intrinsic : MarkFunction p Prop) : MarkFunction p Prop := fun Q r s xs =>
  let f:=fieldForm A Q r
  let Z:=MainOriginalFibreMoment.hits (e:=e) (q:=p) N θ A .ordinary Q r s
  let μ:=finiteMean N.size (ShortScorePhysicalWidth.sigma N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) Z
  intrinsic Q r s xs ∨ MainMarkedGridException.bad N e p Q r s ∨
    μ/2 < |Z (PhysicalFiniteSampler.decode (n+2) xs)-μ|

def mass {n p : ℕ} [NeZero p] (u : Sampler) (m : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (E : MarkFunction p Prop) :=
  markedMean u m f (fun Q r s xs => if E Q r s xs then (1:ℝ) else 0)/(p:ℝ)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ:=printedTheta N e
    ∀A : BaseFamily N n,∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let u:=originalSampler N large sp
    let f:=fieldForm A
    ∀I : (k : ℕ)→(p : P k)→MarkFunction p.val Prop,
    let direct:=∑k∈valid N e θ,∑p : P k,
      letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
      mass u (M N) f (own (e:=e) θ A (I k p))
    let intrinsic:=∑k∈valid N e θ,∑p : P k,
      letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
      mass u (M N) f (I k p)
    direct≤ intrinsic+(3+2*MainMarkedGridException.constant)*(D N)^(-6*B N)*(1+log ((2^e:ℕ):ℝ)) := by
  filter_upwards [MainObservedHalfTail.withGrid rh grh 1 zero_lt_one,printedStep,IntegerInputScales.geometry]
    with N grid step geo
  intro n e deg elo ehi rough θ A large sp u f I direct intrinsic
  let K := (3+2*MainMarkedGridException.constant)*(D N)^(-6*B N)
  have K0 : 0≤K := mul_nonneg (by norm_num [MainMarkedGridException.constant]) (rpow_nonneg (zero_le_one.trans geo.1) _)
  let X := fun k (p : P k) =>
    letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
    mass u (M N) f (own (e:=e) θ A (I k p))
  let Y := fun k (p : P k) =>
    letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
    mass u (M N) f (I k p)
  have single (k : ℕ) (hk : k∈valid N e θ) (p : P k) : X k p≤Y k p+K*(1/(p.val:ℝ)) := by
    obtain ⟨rng,pr⟩ := mem_filter.mp p.property
    letI : Fact p.val.Prime := ⟨pr⟩
    obtain ⟨pl,pu⟩ := mem_Ioc.mp rng
    have klo := (mem_Ico.mp hk).1
    have khi := (mem_Ico.mp hk).2
    have plo : 2^baseBits N≤p.val :=
      (Nat.pow_le_pow_right (by decide) ((le_max_left _ _ : baseBits N≤next N e θ).trans klo)).trans pl.le
    have phi : p.val≤2^e := by
      apply pu.trans
      rw [mul_comm,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) khi
    have g := grid n e p.val deg elo ehi pr plo phi rough .ordinary A large sp (I k p)
    have scaled := div_le_div_of_nonneg_right g (Nat.cast_nonneg p.val)
    let raw := markedMean u (M N) f (fun Q r (s : ZMod p.val) xs =>
       let Z:=MainOriginalFibreMoment.hits (e:=e) (q:=p.val) N θ A .ordinary Q r s
       let μ:=finiteMean N.size (ShortScorePhysicalWidth.sigma N)
          (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) Z
       if I k p Q r s xs ∨ MainMarkedGridException.bad N e p.val Q r s ∨
          μ/2 < |Z (PhysicalFiniteSampler.decode (n+2) xs)-μ| then 1 else 0)
    apply le_trans (b:=raw/(p.val:ℝ))
    · exact (show X k p=_ from by
        dsimp only [X,mass,own,Mode.ask,raw]
        congr 2
        funext Q r s xs
        apply @ite_congr <;> intros <;> rfl).le
    · exact scaled.trans_eq (show _/_=Y k p+K*(1/(p.val:ℝ)) by dsimp only [Y,mass,K];ring)
  have all := sum_le_sum (s:=valid N e θ) (fun k hk=>sum_le_sum (s:=(univ : Finset (P k))) (fun p _=>single k hk p))
  simp_rw [sum_add_distrib,←mul_sum] at all
  have harm : (∑k∈valid N e θ,∑p : P k,(1:ℝ)/(p.val:ℝ))≤1+log ((2^e:ℕ):ℝ) := by
    have rr (k : ℕ) : (∑p : P k,(1:ℝ)/(p.val:ℝ))=∑p∈parentBand k,(1:ℝ)/(p:ℝ) := by
      rw [show (univ : Finset (P k))=(parentBand k).attach from univ_eq_attach _]
      exact sum_attach (parentBand k) (fun p : ℕ=>(1:ℝ)/(p:ℝ))
    simp_rw [rr]
    exact MainPrintedCapPartition.reciprocal (step e elo ehi).2.2.1
  exact all.trans (add_le_add_right (mul_le_mul_of_nonneg_left harm K0) _)
theorem weighted {n p : ℕ} [NeZero p] (u : Sampler) (m : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (E : MarkFunction p Prop) :
    markedMean u m f (fun Q r s xs=>if E Q r s xs then 1/(p:ℝ) else 0)=mass u m f E := by
  have h : (fun Q r (s : ZMod p) xs => if E Q r s xs then 1/(p:ℝ) else 0)=
      (fun Q r s xs => (1/(p:ℝ))*(if E Q r s xs then 1 else 0)) := by
    funext Q r s xs
    by_cases a : E Q r s xs <;> simp [a]
  rw [h,scaleOnMarks]
  dsimp only [mass]
  ring

end MainPrintedDirectFailure
#print axioms MainPrintedDirectFailure.original

#print axioms MainPrintedDirectFailure.weighted
