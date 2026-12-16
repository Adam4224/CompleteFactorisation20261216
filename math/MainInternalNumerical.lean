module

public import MainRoutedGate
public import MainParentActualCandidates

@[expose] public section

/-! Astra 6.2. The internal gates verify the full rational numerator and
the field norm divided by the parent prime. The second tape is drawn only
at histories which reach the algebraic call. -/
noncomputable section
namespace MainInternalNumerical
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open MainParentChildIncidences
open FifthPrintedStoppedSource
open FifthPrintedGateWiring (Report TreeResult rawChecks accepts acceptsSmooth globalFactor misses incompleteTrees missesFromTrees)
open scoped Classical
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000

theorem shape {d p y M V Q r z : ℕ} [Fact p.Prime] (s : ZMod p)
    (F : FieldIncidences.Form d) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (root : FieldIncidences.isRoot F p s.val) :
    let D:=FifthChildRationalPopulation.rawBox p M V Q r s
    let R:=childBox p y M V Q r s
    let Z:=FieldIncidences.candidates F (carrier y M V Q r) z p s.val
    let a:=fun v : Point=>r*v.2-Q*v.1
    let b:=fun v : Point=>FieldIncidences.norm F v/p
    (∀v∈D,rawChecks v → ∀fs,accepts y (a v) fs → v∈R) ∧
    (∀v∈R,∀fs,accepts z (b v) fs → v∈Z) ∧
    (∀v∈Z,rawChecks v ∧ SmoothIntervals.smooth y (a v) ∧ SmoothIntervals.smooth z (b v)) := by
  intro D R Z a b
  have bx : R=FieldIncidences.incoming F (carrier y M V Q r) p s.val :=
    MainParentActualCandidates.box s F hQ hr root
  refine ⟨?_,?_,?_⟩
  · intro v hv basic fs ok
    simp only [D,FifthChildRationalPopulation.rawBox,mem_filter,mem_product] at hv
    obtain ⟨⟨av,bv⟩,lt,lo,hi,sl,_⟩:=hv
    simp only [R,childBox,childDenominators,mem_filter,mem_product]
    exact ⟨⟨av,bv,basic.1⟩,lt,lo,hi,acceptsSmooth ok,basic.2,sl⟩
  · intro v hv fs ok
    rw [bx] at hv
    simp only [FieldIncidences.incoming,mem_filter] at hv
    simp only [Z,FieldIncidences.candidates,FieldIncidences.parents,mem_filter]
    exact ⟨⟨hv.1,hv.2.1,hv.2.2.2,acceptsSmooth ok⟩,hv.2.2.1⟩
  · intro v hv
    simp only [Z,FieldIncidences.candidates,FieldIncidences.parents,mem_filter] at hv
    obtain ⟨⟨inS,un,dv,sm⟩,sl⟩:=hv
    have rat : v∈R := by
      rw [bx]
      simp only [FieldIncidences.incoming,mem_filter]
      exact ⟨inS,un,sl,dv⟩
    simp only [R,childBox,childDenominators,mem_filter,mem_product] at rat
    obtain ⟨⟨_,_,prime⟩,_,_,_,smooth,primitive,_⟩:=rat
    exact ⟨⟨prime,primitive⟩,smooth,sm⟩

theorem trees {d p y M V Q r z : ℕ} [Fact p.Prime] (N : ℕ) (s : ZMod p)
    (F : FieldIncidences.Form d) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (root : FieldIncidences.isRoot F p s.val)
    (K : Finset Point) (sub : K⊆FieldIncidences.candidates F (carrier y M V Q r) z p s.val)
    {GR GA H : Type*} [Fintype GR] [Fintype GA] :
    let D:=FifthChildRationalPopulation.rawBox p M V Q r s
    let R:=childBox p y M V Q r s
    let Z:=FieldIncidences.candidates F (carrier y M V Q r) z p s.val
    let a:=fun v : Point=>r*v.2-Q*v.1
    let b:=fun v : Point=>FieldIncidences.norm F v/p
    ∀ (rat : H→(v : Point)→GR→TreeResult (a v)) (alg : H→(v : Point)→GR→GA→TreeResult (b v))
      (complete : H→Point→GR→GA→Bool),
      (∀h v,v∈K → 16*(incompleteTrees N y (rat h v)).card≤Fintype.card GR) →
      (∀h v g,v∈K → globalFactor N ((rat h v g).report y)=none →
        accepts y (a v) ((rat h v g).report y).factors →
        16*(incompleteTrees N z (alg h v g)).card≤Fintype.card GA) →
      Gates D R Z K (observe N D K (MainRoutedGate.rankCall D N y z a b
        (fun h v g=>(rat h v g).report y) (fun h v g j=>(alg h v g j).report z) complete)) := by
  intro D R Z a b rat alg complete rb ab
  obtain ⟨rpoint,zpoint,basic⟩:=shape (y:=y) (V:=V) (z:=z) s F hQ hr root
  apply MainRoutedGate.rankGates D R Z K N y z a b rpoint zpoint (fun v h=>(basic v (sub h)).1)
  · intro h v hv
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N y (rat h v) (basic v (sub hv)).2.1)).trans (rb h v hv)
  · intro h v g hv noR ar
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N z (alg h v g) (basic v (sub hv)).2.2)).trans (ab h v g hv noR ar)

end MainInternalNumerical
#print axioms MainInternalNumerical.trees
