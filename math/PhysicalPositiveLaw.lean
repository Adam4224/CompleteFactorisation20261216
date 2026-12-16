module

public import PhysicalCellCover
public import PhysicalSignedPhase

@[expose] public section

/-! Astra 6.2. Positive all-angle bound under the original root-conditioned
coefficient law, with its relative Gaussian distortion. -/
noncomputable section
namespace PhysicalPositiveLaw
open Finset FibreWeights GaussianMarginals PhysicalCoefficientGrid PhysicalCoefficientLaw
open CoefficientPhaseLattice CoefficientRectangles BinaryCoefficientLaw CoefficientCellLaw PhysicalCellCover
open GaussianPair GaussianFibres GaussianSlice
open scoped BigOperators Classical

theorem mixture {ι α : Type*} [Fintype ι] (w f : ι×α→ℝ) (ws : Summable w) (wp : 0<∑'j,w j)
    (wn : ∀j,0≤w j) (bounded : ∀j,|f j|≤1) (E : ℝ) (each : ∀i,
    (∑'j,w (i,j)*f (i,j))≤E*(∑'j,w (i,j))) : mean w f≤E := by
  apply (div_le_iff₀ wp).mpr
  have sf := CoefficientLaw.boundedMul ws wn f bounded
  rw [sf.tsum_prod,ws.tsum_prod,tsum_fintype,tsum_fintype,mul_sum]
  exact sum_le_sum (fun i _ => each i)

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)

def interval (m : ℕ) : Interval m := ⟨0,2*m,le_rfl,1,by decide⟩

theorem measurement (f f' : ℕ→ℝ) (p : Tags g n r) : tests g n r a f f' (point g n r p)=
    f (xval g n r a p).natAbs*f' (yval g n r a p).natAbs :=
  (matched g n r a (interval _) (interval _) f f' p).2.symm

theorem fromCentral (f f' : ℕ→ℝ) (f01 : ∀i,0≤f i ∧ f i≤1) (g01 : ∀i,0≤f' i ∧ f' i≤1)
    {R A B : ℝ} (rz : 0≤R) (az : 0≤A) (bz : 0≤B) :
    let τ := sinAngle g n
    let ρ := corr g n
    let τp := (PhysicalPairOmission.angles g n).1
    let z := PhysicalPairOmission.zeroTag g n r
    ∀(ax : thetaError (1*(X g n r a z).width/(X g n r a z).step)≤1/2)
     (ay : thetaError (τ*(Y g n r a z).width/(Y g n r a z).step)≤1/2),
    (∀t:Fin r.k.natAbs,let x := X g n r a t
                        let m := x.mesh 1 zero_lt_one ax
                        ∑i∈m.central x.center R,f (xval g n r a (t,i,0)).natAbs≤m.scale*A) →
    (∀t:Fin r.k.natAbs,let x := X g n r a t
                        let y := Y g n r a t
                        let m := x.mesh 1 zero_lt_one ax
                        let v := y.mesh τ τp ay
                        ∀i∈m.central x.center R,∑j∈v.central (centre x y ρ i) R,f' (yval g n r a (t,0,j)).natAbs≤v.scale*B) →
    |conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r) (tests g n r a f f')|≤
      ((1+err g)^n/(1-err g)^n)*(4*((A+4*tail R)*(B+4*tail R)+8*tail R)) := by
  intro τ ρ τp z ax ay outer inner
  let E := 4*((A+4*tail R)*(B+4*tail R)+8*tail R)
  let obs := tests g n r a f f'
  let o := fun p : Tags g n r => obs (point g n r p)
  have obs0 (j) : 0≤obs j := mul_nonneg (f01 _).1 (g01 _).1
  have obs1 (j) : |obs j|≤1 := by rw [abs_of_nonneg (obs0 _)];exact (mul_le_mul (f01 _).2 (g01 _).2 (g01 _).1 zero_le_one).trans_eq (one_mul 1)
  have sf := facts g n r a
  have wn (p : Tags g n r) : 0≤weight g n r a p := (Real.exp_pos _).le
  have mm : mean (weight g n r a) o≤E := by
    apply mixture _ _ sf.1 sf.2 wn (fun p => obs1 _) E
    intro t
    let x := X g n r a t
    let y := Y g n r a t
    let m := x.mesh 1 zero_lt_one ax
    let v := y.mesh τ τp ay
    let F (i : ℤ) := f (xval g n r a (t,i,0)).natAbs
    let G (j : ℤ) := f' (yval g n r a (t,0,j)).natAbs
    have eq (p : ℤ×ℤ) : weight g n r a (t,p)=gridWeight m v x.center (centre x y ρ) p :=
      factor x y τp ax ay p
    have tag (p : ℤ×ℤ) : o (t,p)=F p.1*G p.2 := measurement g n r a _ _ _
    change (∑'p : ℤ×ℤ,weight g n r a (t,p)*o (t,p))≤E*∑'p : ℤ×ℤ,weight g n r a (t,p)
    simp only [eq,tag]
    have row := GaussianPair.probability m v x.center (centre x y ρ) R A B rz az bz F G
      (fun _ => (f01 _).1) (fun _ => (f01 _).2) (fun _ => (g01 _).1) (fun _ => (g01 _).2) (outer t) (inner t)
    have positive := (div_pos (mul_pos m.scale_pos v.scale_pos) (by norm_num : (0:ℝ)<4)).trans_le (denominator m v x.center (centre x y ρ))
    exact (div_le_iff₀ positive).mp row
  have nonneg : 0≤mean (weight g n r a) o := div_nonneg (tsum_nonneg (fun p => mul_nonneg (wn p) (obs0 _))) sf.2.le
  have norm := normalized g n r a obs obs1
  simp only [abs_of_nonneg (obs0 _)] at norm
  change |conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n r) obs|≤|mean (weight g n r a) o|+_*mean (weight g n r a) o at norm
  rw [abs_of_nonneg nonneg] at norm
  let c := (1+err g)^n/(1-err g)^n
  have ep : 0≤err g := thetaErrorNonneg (div_pos (zero_lt_one.trans_le g.σlarge)
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos g.wp)))
  have cp : 0≤c := div_nonneg (pow_nonneg (by linarith only [ep] : 0≤1+err g) _) (pow_nonneg (sub_nonneg.mpr g.fine.le) _)
  apply norm.trans
  calc _ = c*mean (weight g n r a) o := by change _=c*_;dsimp only [c];ring
       _ ≤ c*E := mul_le_mul_of_nonneg_left mm cp

end PhysicalPositiveLaw
#print axioms PhysicalPositiveLaw.fromCentral
