module

public import ResidueVectorMass
public import RootSystems

@[expose] public section

/-! Astra 6.2. An arbitrary compatible CRT system of affine
polynomial roots for the bounded coefficient sampler. The probability
lower bound used in conditioning is derived from the polynomial system. -/
noncomputable section
namespace CompatibleFiniteRoots
open Real Finset PhysicalFiniteSampler FiniteGaussianCost FiniteGaussianRoot VectorCoefficientLaw
open CoefficientLaw GaussianFibres SamplerTransfer RootLikelihood ResidueVectorMass
open scoped BigOperators Classical

structure System (ι : Type*) (d : ℕ) where
  p : ι→ℕ
  r : ι→ℕ
  prime : ∀i,Fact (p i).Prime
  cop : Pairwise fun i k => (p i).Coprime (p k)
  value : (i : ι)→Fin (r i)→ZMod (p i)
  base : (i : ι)→Fin (r i)→ZMod (p i)
  mult : (i : ι)→Fin (r i)→ZMod (p i)
  distinct : ∀i,Function.Injective (value i)
  degree : ∀i,r i≤d
  invert : ∀i a,mult i a≠0

namespace System
variable {ι : Type*} [Fintype ι] {d : ℕ} (g : System ι d)

def modulus := ∏i,g.p i
def index := ∏i,g.p i^g.r i

theorem modPos : 0<g.modulus := prod_pos (fun i _ => (g.prime i).out.pos)
theorem idxPos : 0<g.index := prod_pos (fun i _ => pow_pos (g.prime i).out.pos _)
instance : NeZero g.modulus := ⟨g.modPos.ne'⟩

def valid (v : Fin d→ZMod g.modulus) := ∀i a,
  g.base i a+g.mult i a*(∑k : Fin d,(ZMod.prodEquivPi g.p g.cop (v k)) i*g.value i a^(k:ℕ))=0

def solutions := univ.filter g.valid

def event := {c : Fin d→ℤ | residues g.modulus c∈g.solutions}

theorem count : g.solutions.card*g.index=g.modulus^d := by
  let e : {v // g.valid v} ≃ (g.solutions : Type _) := Equiv.subtypeEquivRight (fun v => by simp [solutions])
  have card : Nat.card {v // g.valid v}=g.solutions.card := (Nat.card_congr e).trans (by
    rw [Nat.card_eq_fintype_card];exact Fintype.card_coe _)
  rw [←card]
  exact RootSystems.compatibleCard d g.p g.r g.prime g.cop g.value g.base g.mult g.distinct g.degree g.invert

theorem mass {s : ℝ} (sp : 1≤s) (flat : 2≤s/(g.modulus:ℝ)) (width : log (1024*((d:ℝ)+1))≤Real.pi*(s/g.modulus)^2) :
    let P := (∑'c : Fin d→ℤ,raw s c*g.event.indicator (fun _ => (1:ℝ)) c)/(total s)^d
    1/(2*(g.index:ℝ))≤P ∧ P≤2/(g.index:ℝ) := by
  intro P
  have E := ResidueVectorMass.probability sp g.modPos g.solutions g.index g.count flat width
  have eq (c : Fin d→ℤ) : g.event.indicator (fun _ => (1:ℝ)) c=
      (g.solutions:Set (Fin d→ZMod g.modulus)).indicator (fun _ => (1:ℝ)) (residues g.modulus c) := by
    by_cases h : residues g.modulus c∈g.solutions <;> simp [event,Set.indicator,h]
  simpa only [P,eq] using E

theorem conditional (j σ : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d≤j)
    (w : ℤ→ℝ) (M : ℝ) (M0 : (points σ j).card≤M) (M1 : M≤6*(radius σ j:ℝ))
    (nz : ∀a∈points σ j,0≤w a)
    (rounds : ∀a∈points σ j,0≤gaussian σ a-w a ∧ gaussian σ a-w a≤precision j)
    (flat : 2≤(σ:ℝ)/g.modulus) (width : log (1024*((d:ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2)
    (imax : (g.index:ℝ)≤exp ((j:ℝ)^2)) (f : (Fin d→ℤ)→ℝ) (hf : ∀c,0≤f c ∧ f c≤1) :
    let Q := vector (draw (points σ j) w M (j^24)) d
    let support := accepts id g.event
    let den := Q (mask support (fun _ => 1))
    0<den ∧ |Q (mask support (read id f))/den-FibreWeights.conditioned (raw σ) id g.event f|≤exp (-((j:ℝ)^9)) := by
  have sr : (1:ℝ)≤σ := by exact_mod_cast sp
  exact transfer j σ d jl sp dj w M M0 M1 nz rounds g.index (Nat.cast_pos.mpr g.idxPos) imax id g.event f hf (g.mass sr flat width).1

end System
end CompatibleFiniteRoots
#print axioms CompatibleFiniteRoots.System.count
#print axioms CompatibleFiniteRoots.System.conditional
