module

public import SamplingPrimeMarkedMain
public import PhysicalJointPrimeMoments

@[expose] public section

/-! Astra 6.2. Uniformity over all admitted inputs and marked-prime setups in the two accepted rational-prime moments. -/
noncomputable section
namespace PhysicalMarkedPrimeUniform
open Filter Real FifthIncoming SamplingPrimeMarkedMain PhysicalJointPrimeMoments
open scoped Classical Topology

theorem ofSequences {T : ℕ→Type*} (P : ∀N,T N→Prop)
    (each : ∀(input : ℕ→ℕ),Tendsto input atTop atTop → ∀(s : ∀i,T (input i)),∀ᶠ i in atTop,P (input i) (s i)) :
    ∀ᶠ N in atTop,∀s : T N,P N s:=by
  by_contra no
  rw [eventually_atTop] at no
  push_neg at no
  choose f above s fail using no
  have ft : Tendsto f atTop atTop:=tendsto_atTop.mpr (fun m=>(eventually_ge_atTop m).mono (fun i hi=>hi.trans (above i)))
  obtain ⟨i,good⟩:=(each f ft s).exists
  exact fail i good

theorem accepted (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀s : Setup N,|s.moment 1-first|≤ε ∧ |s.moment 2-second|≤ε:=by
  apply ofSequences (fun _ s=>_)
  intro input top setups
  obtain ⟨a,b⟩:=along rh input top setups
  filter_upwards [Metric.tendsto_nhds.mp a ε ep,Metric.tendsto_nhds.mp b ε ep] with i one two
  exact ⟨one.le,two.le⟩

end PhysicalMarkedPrimeUniform
#print axioms PhysicalMarkedPrimeUniform.accepted
