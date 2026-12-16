module

public import LPPDetExact
public import LPPFrobeniusSpectrum

@[expose] public section

/-! Astra 6.2. The exact determinant quotient on both ends of the
finite Frobenius incidence map. -/
noncomputable section
namespace LPPDetCommuting
set_option maxHeartbeats 10500000
set_option maxRecDepth 14000

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {d : V→ₗ[K] W} {a : V→ₗ[K] V} {b : W→ₗ[K] W}

theorem preserveKer (comm : b.comp d=d.comp a) :
    ∀ x∈LinearMap.ker d,a x∈LinearMap.ker d := by
  intro x hx
  have e : b (d x)=d (a x) := DFunLike.congr_fun comm x
  rw [LinearMap.mem_ker.mp hx,map_zero] at e
  exact LinearMap.mem_ker.mpr e.symm

theorem preserveRange (comm : b.comp d=d.comp a) :
    ∀ y∈LinearMap.range d,b y∈LinearMap.range d := by
  rintro _ ⟨x,rfl⟩
  exact ⟨a x,(DFunLike.congr_fun comm x).symm⟩

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem identity (comm : b.comp d=d.comp a) :
    LinearMap.det b * LinearMap.det (a.restrict (preserveKer comm)) =
      LinearMap.det a *
      LinearMap.det ((LinearMap.range d).mapQ (LinearMap.range d) b
        (fun _ h=>preserveRange comm _ h)) := by
  let J := LinearMap.ker d
  let I := LinearMap.range d
  let e := d.quotKerEquivRange
  let aQ := J.mapQ J a (fun _ h=>preserveKer comm _ h)
  let bI := b.restrict (preserveRange comm)
  have hA := LPPDetExact.determinant J a (preserveKer comm)
  have hB := LPPDetExact.determinant I b (preserveRange comm)
  have equiv : e.toLinearMap.comp aQ = bI.comp e.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective J y
    apply Subtype.ext
    exact (DFunLike.congr_fun comm x).symm
  have conjugate : bI = ((e:V ⧸ J→ₗ[K] I).comp aQ).comp (e.symm:I→ₗ[K] V ⧸ J) := by
    apply LinearMap.ext
    intro y
    have H := DFunLike.congr_fun equiv (e.symm y)
    change (e (aQ (e.symm y)):I)=bI (e (e.symm y)) at H
    rw [e.apply_symm_apply] at H
    exact H.symm
  have cap : LinearMap.det bI=LinearMap.det aQ := by
    rw [conjugate]
    exact LinearMap.det_conj aQ e
  rw [hA,hB]
  change LinearMap.det bI * _ * _ = _ * LinearMap.det aQ * _
  rw [cap]
  ring

end LPPDetCommuting

set_option linter.hashCommand false in
#print axioms LPPDetCommuting.identity
