module

public import LPPIntegerLatticeIndex
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-! Astra 6.2. Index multiplication through the actual additive coefficient
lattice, including the two independent real-order coefficients of the
quartic intermediate order. -/
noncomputable section
namespace LPPLinearIndexTower
open scoped BigOperators
set_option maxHeartbeats 5000000

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def index (f : A→ₗ[ℤ] B) : ℕ := Nat.card (B ⧸ LinearMap.range f)

theorem index_det {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Module.Basis ι ℤ A) (V : Module.Basis ι ℤ B)
    (f : A→ₗ[ℤ] B) (inj : Function.Injective f) :
    index f=(LinearMap.toMatrix U V f).det.natAbs := by
  let I := U.map (LinearEquiv.ofInjective f inj)
  have ev (j : ι) : ((I j:LinearMap.range f):B)=f (U j) := by
    dsimp only [I]
    rw [Module.Basis.map_apply]
    rfl
  have mat : LinearMap.toMatrix I V (LinearMap.range f).subtype=LinearMap.toMatrix U V f := by
    ext i j
    rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
    exact congrArg (fun x=>V.repr x i) (ev j)
  rw [index,LPPIntegerLatticeIndex.count_of_basis V I,mat]

theorem index_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Module.Basis ι ℤ A) (V : Module.Basis ι ℤ B)
    (f : A→ₗ[ℤ] B) (inj : Function.Injective f) : 0 < index f :=
  LPPIntegerLatticeIndex.count_pos V (U.map (LinearEquiv.ofInjective f inj))

theorem comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Module.Basis ι ℤ A) (V : Module.Basis ι ℤ B) (W : Module.Basis ι ℤ C)
    (f : A→ₗ[ℤ] B) (g : B→ₗ[ℤ] C) (finj : Function.Injective f) (ginj : Function.Injective g) :
    index (g.comp f)=index g*index f := by
  rw [index_det U W (g.comp f) (ginj.comp finj),index_det U V f finj,index_det V W g ginj,
    LinearMap.toMatrix_comp U V W,Matrix.det_mul,Int.natAbs_mul]

theorem prod {A₁ B₁ : Type*} [AddCommGroup A₁] [AddCommGroup B₁]
    (f : A→ₗ[ℤ] B) (g : A₁→ₗ[ℤ] B₁) :
    index (f.prodMap g)=index f*index g := by
  let M := LinearMap.range f
  let N := LinearMap.range g
  let proj := M.mkQ.prodMap N.mkQ
  have surj : Function.Surjective proj := by
    intro y
    obtain ⟨x,hx⟩ := Submodule.mkQ_surjective M y.1
    obtain ⟨z,hz⟩ := Submodule.mkQ_surjective N y.2
    exact ⟨(x,z),Prod.ext hx hz⟩
  have ker : LinearMap.ker proj=LinearMap.range (f.prodMap g) := by
    rw [LinearMap.ker_prodMap,Submodule.ker_mkQ,Submodule.ker_mkQ]
    ext x
    change (x.1∈M ∧ x.2∈N) ↔ ∃ y, f.prodMap g y=x
    constructor
    · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
      exact ⟨(y,z),Prod.ext hy hz⟩
    · rintro ⟨⟨y,z⟩,rfl⟩
      exact ⟨⟨y,rfl⟩,⟨z,rfl⟩⟩
  let E := proj.quotKerEquivOfSurjective surj
  have card := Nat.card_congr E.toAddEquiv.toEquiv
  rw [ker,Nat.card_prod] at card
  exact card

end LPPLinearIndexTower

set_option linter.hashCommand false in
#print axioms LPPLinearIndexTower.comp
set_option linter.hashCommand false in
#print axioms LPPLinearIndexTower.prod
