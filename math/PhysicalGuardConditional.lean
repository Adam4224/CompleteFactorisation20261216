module

public import PhysicalGuardFamily

@[expose] public section

/-! Astra 6.2. Guard failure on a compatible root system under the
literal finite coefficient law after conditioning on that root. -/
noncomputable section
namespace PhysicalGuardConditional
open Finset Real PhysicalGuardFamily PhysicalGuardFibres RootLikelihood ResidueVectorMass
open GaussianFibres BoundedGaussian PhysicalFiniteSampler FiniteGaussianRoot
open FiniteGaussianCost VectorCoefficientLaw SamplerTransfer CompatibleFiniteRoots
open CoefficientLaw (raw)
open scoped Classical BigOperators

def fails {d p : ℕ} (cut : (Fin d→ZMod p)→ZMod p) (x : Fin (d+1)→ℤ) : ℝ :=
  if (x 0:ZMod p)=cut (fun i=>x i.succ) then 1 else 0

theorem between {d p : ℕ} (cut : (Fin d→ZMod p)→ZMod p) (x : Fin (d+1)→ℤ) :
    0≤fails cut x ∧ fails cut x≤1 := by unfold fails;split <;> norm_num

theorem ideal {d m p : ℕ} [NeZero p] (cop : m.Coprime p) (cut : (Fin d→ZMod p)→ZMod p)
    (m0 : 0<m) (p0 : 0<p) {σ : ℝ} (ms : (m:ℝ)≤σ) (S : Finset (Fin (d+1)→ZMod m))
    (support : 0<mass σ S) :
    FibreWeights.conditioned (raw σ) id {x : Fin (d+1)→ℤ | residues m x∈S}
      (fails cut)≤6*(1/(p:ℝ)+(m:ℝ)/σ) := by
  let R := {x : Fin (d+1)→ℤ | residues m x∈S}
  let den := ∑'x : Fin (d+1)→ℤ,raw σ x*R.indicator (fun _=>(1:ℝ)) x
  let num := ∑'x : Fin (d+1)→ℤ,raw σ x*R.indicator (fails cut) x
  have dEq : den/(total σ)^(d+1)=mass σ S := rfl
  have nEq : num/(total σ)^(d+1)=mass σ (bad cop cut S) := by
    unfold mass;dsimp only [num]
    congr 1;apply tsum_congr;intro x
    by_cases h : residues m x∈S <;> by_cases f : (x 0:ZMod p)=cut (fun i=>x i.succ) <;>
      simp [Set.indicator,R,h,f,bad_iff,fails]
  have nz : (total σ)^(d+1)≠0 := by intro z;rw [←dEq,z,div_zero] at support;exact lt_irrefl _ support
  change num/den≤_
  rw [←div_div_div_cancel_right₀ nz num den,nEq,dEq]
  exact (div_le_iff₀ support).mpr (original cop cut m0 p0 ms S)

theorem bounded {ι : Type*} [Fintype ι] {d p : ℕ} [NeZero p] (g : System ι (d+1))
    (p0 : 0<p) (cop : g.modulus.Coprime p) (cut : (Fin d→ZMod p)→ZMod p)
    (j σ : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : d+1≤j)
    (w : ℤ→ℝ) (M : ℝ) (M0 : (points σ j).card≤M) (M1 : M≤6*(radius σ j:ℝ))
    (nz : ∀a∈points σ j,0≤w a)
    (rounds : ∀a∈points σ j,0≤gaussian σ a-w a ∧ gaussian σ a-w a≤precision j)
    (flat : 2≤(σ:ℝ)/g.modulus) (width : log (1024*(((d+1:ℕ):ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2)
    (imax : (g.index:ℝ)≤exp ((j:ℝ)^2)) :
    let Q := vector (draw (points σ j) w M (j^24)) (d+1)
    let support := accepts id g.event
    let den := Q (mask support (fun _=>1))
    0<den ∧ Q (mask support (read id (fails cut)))/den ≤
      6*(1/(p:ℝ)+(g.modulus:ℝ)/σ)+exp (-((j:ℝ)^9)) := by
  intro Q support den
  have mz : 0<(g.modulus:ℝ) := Nat.cast_pos.mpr g.modPos
  have ms : (g.modulus:ℝ)≤σ := by linarith only [(le_div_iff₀ mz).mp flat,mz]
  have sr : 1≤(σ:ℝ) := by exact_mod_cast sp
  have lo := (g.mass sr flat width).1
  have mass_eq : (∑'x,raw (σ:ℝ) x*g.event.indicator (fun _=>(1:ℝ)) x)/(total (σ:ℝ))^(d+1)=mass (σ:ℝ) g.solutions := rfl
  rw [mass_eq] at lo
  have im := ideal cop cut g.modPos p0 ms g.solutions
    ((one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr g.idxPos))).trans_le lo)
  have b:=g.conditional j σ jl sp dj w M M0 M1 nz rounds flat width imax (fails cut) (between cut)
  change FibreWeights.conditioned (raw (σ:ℝ)) id g.event (fails cut)≤_ at im
  have delta:= (abs_le.mp b.2).2
  change Q (mask support (read id (fails cut)))/den-FibreWeights.conditioned (raw (σ:ℝ)) id g.event (fails cut)≤_ at delta
  exact ⟨b.1,by linarith only [delta,im]⟩
end PhysicalGuardConditional
