-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0454
public import DZ436.P0427
public import DZ436.P0273
public import DZ436.P0460
public import DZ436.P0292

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.InverseTransportCovariance
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentTransportChoiceAlgebra

open KPContActualCotangentCountableShrinking
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem eqRec_places {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (s : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i) :
    (h ▸ s).places = s.places := by
  cases h; rfl

private theorem eqRec_rep {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (s : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i) :
    (h ▸ s).kind.representative = s.kind.representative := by
  cases h; rfl

private theorem eqRec_splitting {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (s : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i) :
    (h ▸ s).splitting = s.splitting := by
  cases h; rfl

private theorem eqRec_cast_symm {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (y : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) j) :
    h ▸ (h.symm ▸ y) = y := by
  cases h; rfl

private theorem eqRec_trans_symm {i j k : Fin (H.atlas U).componentCount}
    (h₁ : i = j) (h₂ : j = k)
    (X : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) k) :
    h₁.symm ▸ (h₂.symm ▸ X) = (h₁.trans h₂).symm ▸ X := by
  cases h₁; cases h₂; rfl

private theorem targetChart_places (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).places = placeEquiv F ζ hζ := by
  unfold targetChart
  rw [eqRec_places]
  rfl

private theorem targetChart_rep (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).kind.representative = 1 := by
  unfold targetChart
  rw [eqRec_rep]
  rfl

private theorem targetChart_splitting (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).splitting = fun _ => 1 := by
  unfold targetChart
  rw [eqRec_splitting]
  rfl

private theorem targetChart_cast (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    h ▸ targetChart a b h = isotropyChart b := by
  unfold targetChart
  exact eqRec_cast_symm h (isotropyChart b)

private theorem shrunkChart_separated (C : ShrunkChart F ζ hζ U R P H)
    (g : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H C.component)
    (x : KPCuspGenuineMonodromy.SymmetricSpace F)
    (hx : x ∈ C.domain) (hg : g • x ∈ C.domain) : g ∈ C.Isotropy := by
  let g' : KPContSectorPhaseComponentCharts.ArchComponent F ζ hζ U R P H C.component :=
    ⟨KPContSectorPhaseComponentCharts.complexProjectiveEmbedding F g.val,
      Subgroup.mem_map.mpr ⟨g.val, g.property, rfl⟩⟩
  have hh : g' ∈ MulAction.stabilizer _ C.center :=
    C.larger.separated g' ⟨g • x,
      ⟨x, C.closure_subset (subset_closure hx),
        KPContSectorPhaseComponentCharts.complexProjectiveEmbedding_smul F g.val x⟩,
      C.closure_subset (subset_closure hg)⟩
  apply MulAction.mem_stabilizer_iff.mpr
  have ht := MulAction.mem_stabilizer_iff.mp hh
  change KPContSectorPhaseComponentCharts.complexProjectiveEmbedding F g.val • C.center =
    C.center at ht
  rwa [KPContSectorPhaseComponentCharts.complexProjectiveEmbedding_smul] at ht

private theorem labeledA_labeledAInv' (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA p (labeledAInv p y) = y := by
  funext k
  simp [labeledAInv, labeledA]

 def Phi (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (γ : KPCuspArithmetic.PGL2 F) (x : KPContCotangentActualOverlap.M F) : KPContCotangentActualOverlap.M F :=
  labeledAInv (placeEquiv F ζ hζ) (γ • labeledA (placeEquiv F ζ hζ) x)

private theorem Phi_mul (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (γ δ : KPCuspArithmetic.PGL2 F) (x : KPContCotangentActualOverlap.M F) :
    Phi ζ hζ (γ * δ) x = Phi ζ hζ γ (Phi ζ hζ δ x) := by
  simp only [Phi, mul_smul, labeledA_labeledAInv']

private theorem arrow_psi_eq_Phi {i : Fin (H.atlas U).componentCount}
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (hA : A.places = placeEquiv F ζ hζ) (hAr : A.kind.representative = 1)
    (hB : B.places = placeEquiv F ζ hζ) (hBr : B.kind.representative = 1)
    (e : Arrow A B) : e.psi = Phi ζ hζ (e.gamma : KPCuspArithmetic.PGL2 F) := by
  funext x
  simp only [Arrow.psi, coordinateMap, Phi, hA, hAr, hB, hBr]
  simp

 def Op (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (γ : KPCuspArithmetic.PGL2 F) (r : rootsOfUnity 3 F) (x : KPContCotangentActualOverlap.M F) :
    E F →L[ℂ] E F :=
  (KPCuspGenuineMonodromy.chi F ζ hζ r : ℂ) •
    KPContCotangentRealOrthogonalComplexification.operatorComplexification
      (Fin (d F) × Fin 3)
      ((CotangentLogCoframe.C (d F) (Phi ζ hζ γ x)).toContinuousLinearMap.comp
        ((fderiv ℝ (Phi ζ hζ γ) x).comp
          (CotangentLogCoframe.H (d F) x).toContinuousLinearMap))

private theorem twistedOperator_eq_Op {i : Fin (H.atlas U).componentCount}
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (hA : A.places = placeEquiv F ζ hζ) (hAr : A.kind.representative = 1)
    (hAs : A.splitting = fun _ => 1)
    (hB : B.places = placeEquiv F ζ hζ) (hBr : B.kind.representative = 1)
    (hBs : B.splitting = fun _ => 1)
    (e : Arrow A B) (x : KPContCotangentActualOverlap.M F) :
    twistedOperator e x = Op ζ hζ (e.gamma : KPCuspArithmetic.PGL2 F) e.root x := by
  have hpsi := arrow_psi_eq_Phi hA hAr hB hBr e
  have hph : e.phase x = (KPCuspGenuineMonodromy.chi F ζ hζ e.root : ℂ) := by
    simp only [Arrow.phase, hBs, hAs]
    congr 1
    simp
  rw [twistedOperator, Op, hph]
  congr 1
  simp only [Q, hpsi]

 def castArrow {i j : Fin (H.atlas U).componentCount} (h : i = j)
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e : Arrow A B) : Arrow (h ▸ A) (h ▸ B) :=
  cast (by cases h; rfl) e

private theorem arrow_gamma_index_cast {i j : Fin (H.atlas U).componentCount} (h : i = j)
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e : Arrow A B) :
    ((castArrow h e).gamma : KPCuspArithmetic.PGL2 F) = (e.gamma : KPCuspArithmetic.PGL2 F) := by
  cases h; rfl

private theorem arrow_gamma_chart_cast {i : Fin (H.atlas U).componentCount}
    {A B B' : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (h : B = B') (e : Arrow A B) : (h ▸ e).gamma = e.gamma := by
  cases h; rfl

private theorem arrow_root_index_cast {i j : Fin (H.atlas U).componentCount} (h : i = j)
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e : Arrow A B) : (castArrow h e).root = e.root := by
  cases h; rfl

private theorem arrow_root_chart_cast {i : Fin (H.atlas U).componentCount}
    {A B B' : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (h : B = B') (e : Arrow A B) : (h ▸ e).root = e.root := by
  cases h; rfl

private theorem arrow_psi_index_cast {i j : Fin (H.atlas U).componentCount} (h : i = j)
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e : Arrow A B) : (castArrow h e).psi = e.psi := by
  cases h; rfl

private theorem arrow_psi_chart_cast {i : Fin (H.atlas U).componentCount}
    {A B B' : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (h : B = B') (e : Arrow A B) : (h ▸ e).psi = e.psi := by
  cases h; rfl

private theorem arrow_domain_index_cast {i j : Fin (H.atlas U).componentCount} (h : i = j)
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e : Arrow A B) : (castArrow h e).domain = e.domain := by
  cases h; rfl

private theorem arrow_domain_chart_cast {i : Fin (H.atlas U).componentCount}
    {A B B' : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (h : B = B') (e : Arrow A B) : (h ▸ e).domain = e.domain := by
  cases h; rfl

private theorem arrow_finite_comparison_index_cast {i j : Fin (H.atlas U).componentCount}
    (h : i = j)
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e : Arrow A B) :
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ ((castArrow h e).gamma) *
        (H.atlas U).representative j =
      KPCuspGenuineMonodromy.central F ζ hζ ((castArrow h e).root)⁻¹ *
        (H.atlas U).representative j * (castArrow h e).levelLift.val := by
  cases h; exact e.finite_comparison

private theorem T_eq_of_twistedOperator {i j : Fin (H.atlas U).componentCount}
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    {A' B' : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) j}
    (e : Arrow A B) (e' : Arrow A' B') (x x' : KPContCotangentActualOverlap.M F)
    (hx : x ∈ e.domain) (hx' : x' ∈ e'.domain)
    (h : twistedOperator e x = twistedOperator e' x') : T e x hx = T e' x' hx' := by
  apply LinearIsometryEquiv.ext
  intro v
  change twistedOperator e x v = twistedOperator e' x' v
  rw [h]

private theorem T_domain_irrel {i : Fin (H.atlas U).componentCount}
    {A B : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e : Arrow A B) (x : KPContCotangentActualOverlap.M F) (h1 h2 : x ∈ e.domain) : T e x h1 = T e x h2 := by
  apply LinearIsometryEquiv.ext
  intro v
  rfl

private theorem central_comm' (ε : rootsOfUnity 3 F)
    (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

private theorem comparison_mul {i : Fin (H.atlas U).componentCount}
    (R₀ : KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
    (γ δ : KPCuspGenuineMonodromy.Component F ζ hζ U R₀)
    (c d : rootsOfUnity 3 F) (u v : U.toOpenSubgroup)
    (hγ : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * R₀ =
      KPCuspGenuineMonodromy.central F ζ hζ c * R₀ * u.val)
    (hδ : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ * R₀ =
      KPCuspGenuineMonodromy.central F ζ hζ d * R₀ * v.val) :
    ∃ w : U.toOpenSubgroup,
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (γ * δ) * R₀ =
        KPCuspGenuineMonodromy.central F ζ hζ (c * d) * R₀ * w.val := by
  refine ⟨u * v, ?_⟩
  change KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (γ * δ) * R₀ =
    KPCuspGenuineMonodromy.central F ζ hζ (c * d) * R₀ *
      ((u : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) * v)
  calc KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (γ * δ) * R₀
      = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
          (KPCuspGenuineMonodromy.central F ζ hζ d * R₀ * v.val) := by
        rw [map_mul, mul_assoc, hδ]
    _ = KPCuspGenuineMonodromy.central F ζ hζ d *
          (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * R₀) * v.val := by
        rw [← mul_assoc, ← mul_assoc, ← central_comm' (F := F) (ζ := ζ) (hζ := hζ) d]
        group
    _ = KPCuspGenuineMonodromy.central F ζ hζ d *
          (KPCuspGenuineMonodromy.central F ζ hζ c * R₀ * u.val) * v.val := by rw [hγ]
    _ = KPCuspGenuineMonodromy.central F ζ hζ (c * d) * R₀ * (u.val * v.val) := by
        have hcd : KPCuspGenuineMonodromy.central F ζ hζ (c * d) =
            KPCuspGenuineMonodromy.central F ζ hζ d *
              KPCuspGenuineMonodromy.central F ζ hζ c := by
          rw [map_mul]
          exact (central_comm' (F := F) (ζ := ζ) (hζ := hζ) d
            (KPCuspGenuineMonodromy.central F ζ hζ c)).symm
        rw [hcd]
        group

private theorem comparison_inv {i : Fin (H.atlas U).componentCount}
    (R₀ : KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U R₀)
    (c : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hγ : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * R₀ =
      KPCuspGenuineMonodromy.central F ζ hζ c * R₀ * u.val) :
    ∃ w : U.toOpenSubgroup,
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ⁻¹ * R₀ =
        KPCuspGenuineMonodromy.central F ζ hζ c⁻¹ * R₀ * w.val := by
  refine ⟨u⁻¹, ?_⟩
  have hγ' : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ =
      KPCuspGenuineMonodromy.central F ζ hζ c * R₀ * u.val * R₀⁻¹ := by
    rw [← hγ]; group
  have hcinv : ((KPCuspGenuineMonodromy.central F ζ hζ) c)⁻¹ =
      KPCuspGenuineMonodromy.central F ζ hζ c⁻¹ :=
    (map_inv (KPCuspGenuineMonodromy.central F ζ hζ) c).symm
  rw [Subgroup.coe_inv, map_inv, hγ']
  simp only [mul_inv_rev, inv_inv]
  rw [hcinv]
  rw [central_comm' (F := F) (ζ := ζ) (hζ := hζ) c⁻¹ R₀]
  calc R₀ * ((↑u)⁻¹ * (R₀⁻¹ * KPCuspGenuineMonodromy.central F ζ hζ c⁻¹)) * R₀
      = R₀ * (↑u)⁻¹ * R₀⁻¹ * KPCuspGenuineMonodromy.central F ζ hζ c⁻¹ * R₀ := by group
    _ = R₀ * (↑u)⁻¹ * R₀⁻¹ * (KPCuspGenuineMonodromy.central F ζ hζ c⁻¹ * R₀) := by group
    _ = R₀ * (↑u)⁻¹ * R₀⁻¹ * (R₀ * KPCuspGenuineMonodromy.central F ζ hζ c⁻¹) := by
          rw [central_comm' (F := F) (ζ := ζ) (hζ := hζ) c⁻¹ R₀]
    _ = R₀ * (↑u)⁻¹ * KPCuspGenuineMonodromy.central F ζ hζ c⁻¹ := by group
    _ = R₀ * (KPCuspGenuineMonodromy.central F ζ hζ c⁻¹ * (↑u)⁻¹) := by
          rw [mul_assoc R₀ (↑u)⁻¹ (KPCuspGenuineMonodromy.central F ζ hζ c⁻¹)]
          rw [← central_comm' (F := F) (ζ := ζ) (hζ := hζ) c⁻¹
            ((u : KPCuspGenuineMonodromy.FiniteCover F ζ hζ)⁻¹)]
    _ = R₀ * KPCuspGenuineMonodromy.central F ζ hζ c⁻¹ * (↑u)⁻¹ := by group

private theorem cast_lifted_places {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (s : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i)
    (hs : s.places = placeEquiv F ζ hζ) :
    (h ▸ s).places = placeEquiv F ζ hζ := by
  rw [eqRec_places, hs]

private theorem cast_lifted_rep {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (s : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i)
    (hs : s.kind.representative = 1) :
    (h ▸ s).kind.representative = 1 := by
  rw [eqRec_rep, hs]

private theorem cast_lifted_splitting {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (s : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i)
    (hs : s.splitting = fun _ => 1) :
    (h ▸ s).splitting = fun _ => 1 := by
  rw [eqRec_splitting, hs]

theorem omega_subset_larger (a : ShrunkChart F ζ hζ U R P H) :
    omega a ⊆ (isotropyChart a).omega := by
  intro x hx
  exact a.closure_subset (subset_closure hx)

def EquivariantSequence (cover : CountableCover F ζ hζ U R P H)
    (f : ℕ → KPContCotangentActualOverlap.M F → E F) : Prop :=
  ∀ (n : ℕ) (γ : Gamma (cover.chart n)) (y : KPContCotangentActualOverlap.M F)
    (hy : y ∈ omega (cover.chart n)),
    f n ((isotropyArrow (cover.chart n) γ).psi y) =
      T (isotropyArrow (cover.chart n) γ) y
        (omega_subset_larger (cover.chart n) hy) (f n y)

def inverseTransport {a b : ShrunkChart F ζ hζ U R P H}
    (ψ : Branch a b) (f : KPContCotangentActualOverlap.M F → E F) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) : E F :=
  (ψ.transport x hx).symm (f (ψ.psi x))

structure Properties (cover : CountableCover F ζ hζ U R P H)
    (f : ℕ → KPContCotangentActualOverlap.M F → E F) : Prop where
  choice_independent : ∀ (a : ShrunkChart F ζ hζ U R P H) (n : ℕ)
    (ψ φ : Branch a (cover.chart n)) (x : KPContCotangentActualOverlap.M F)
    (hψ : x ∈ ψ.domain) (hφ : x ∈ φ.domain),
    inverseTransport ψ (f n) x hψ = inverseTransport φ (f n) x hφ
  composition : ∀ (n : ℕ)
    (a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) (cover.chart n).component)
    (θ : Arrow a b) (ψ : Arrow b (isotropyChart (cover.chart n)))
    (x : KPContCotangentActualOverlap.M F) (hθ : x ∈ θ.domain) (hψ : θ.psi x ∈ ψ.domain),
    (T (comp ψ θ) x ⟨hθ, hψ⟩).symm (f n (ψ.psi (θ.psi x))) =
      (T θ x hθ).symm ((T ψ (θ.psi x) hψ).symm (f n (ψ.psi (θ.psi x))))
  mixed_charts : ∀ (a b : ShrunkChart F ζ hζ U R P H) (n : ℕ)
    (θ : Branch a b) (φ : Branch a (cover.chart n))
    (ψ : Branch b (cover.chart n)) (x : KPContCotangentActualOverlap.M F)
    (hθ : x ∈ θ.domain) (hφ : x ∈ φ.domain) (hψ : θ.psi x ∈ ψ.domain),
    inverseTransport ψ (f n) (θ.psi x) hψ =
      θ.transport x hθ (inverseTransport φ (f n) x hφ)
  identity : ∀ (n : ℕ) (y : KPContCotangentActualOverlap.M F) (hy : y ∈ omega (cover.chart n)),
    (T (KPContCotangentActualOverlap.identity (isotropyChart (cover.chart n)))
      y (omega_subset_larger (cover.chart n) hy)).symm
        (f n ((KPContCotangentActualOverlap.identity (isotropyChart (cover.chart n))).psi y)) =
      f n y
  fixed_fiber : ∀ (n : ℕ) (y : KPContCotangentActualOverlap.M F) (hy : y ∈ omega (cover.chart n)),
    f n y ∈ Fixed (cover.chart n) y (omega_subset_larger (cover.chart n) hy)
  zero_fixed_fiber : ∀ (n : ℕ) (y : KPContCotangentActualOverlap.M F) (hy : y ∈ omega (cover.chart n)),
    Fixed (cover.chart n) y (omega_subset_larger (cover.chart n) hy) = ⊥ → f n y = 0

end DedekindZetaZeroFree.KPContActualCotangentTransportChoiceAlgebra

namespace DedekindZetaZeroFree

open KPContActualCotangentCountableShrinking
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentOverlapRationalBranches
open KPContActualCotangentTransportChoiceAlgebra

theorem kp_cont_actual_cotangent_transport_choice_algebra
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (cover : CountableCover F ζ hζ U R P H)
    (f : ℕ → KPContCotangentActualOverlap.M F → E F) (hf : EquivariantSequence cover f) :
    KPContActualCotangentTransportChoiceAlgebra.Properties cover f := by
  have hCI : ∀ (a : ShrunkChart F ζ hζ U R P H) (n : ℕ)
      (ψ φ : Branch a (cover.chart n)) (x : KPContCotangentActualOverlap.M F)
      (hψ : x ∈ ψ.domain) (hφ : x ∈ φ.domain),
      inverseTransport ψ (f n) x hψ = inverseTransport φ (f n) x hφ := by
    intro a n ψ φ x hψ hφ
    cases ψ with
    | none => exact hψ.elim
    | some e₁ =>
      cases φ with
      | none => exact hφ.elim
      | some e₂ =>
        dsimp only [inverseTransport, Branch.transport, Branch.psi, Branch.domain] at *
        have h₁ := e₁.component_eq
        have h₂ := e₂.component_eq
        have hpsi₁ : e₁.arrow.psi = Phi ζ hζ (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F) :=
          arrow_psi_eq_Phi rfl rfl
            (targetChart_places a (cover.chart n) h₁)
            (targetChart_rep a (cover.chart n) h₁) e₁.arrow
        have hpsi₂ : e₂.arrow.psi = Phi ζ hζ (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) :=
          arrow_psi_eq_Phi rfl rfl
            (targetChart_places a (cover.chart n) h₂)
            (targetChart_rep a (cover.chart n) h₂) e₂.arrow
        set γ₁ : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H
            (cover.chart n).component := (castArrow h₁ e₁.arrow).gamma with hγ₁def
        set γ₂ : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H
            (cover.chart n).component := (castArrow h₂ e₂.arrow).gamma with hγ₂def
        set r₁ : rootsOfUnity 3 F := (castArrow h₁ e₁.arrow).root with hr₁def
        set r₂ : rootsOfUnity 3 F := (castArrow h₂ e₂.arrow).root with hr₂def
        have hγ₁coe : (γ₁ : KPCuspArithmetic.PGL2 F) =
            (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F) := by
          rw [hγ₁def]; exact arrow_gamma_index_cast h₁ e₁.arrow
        have hγ₂coe : (γ₂ : KPCuspArithmetic.PGL2 F) =
            (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) := by
          rw [hγ₂def]; exact arrow_gamma_index_cast h₂ e₂.arrow
        have hr₁ : r₁ = e₁.arrow.root := by rw [hr₁def]; exact arrow_root_index_cast h₁ e₁.arrow
        have hr₂ : r₂ = e₂.arrow.root := by rw [hr₂def]; exact arrow_root_index_cast h₂ e₂.arrow
        have hx₁ : labeledA (placeEquiv F ζ hζ) (e₁.arrow.psi x) =
            (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F) • labeledA (placeEquiv F ζ hζ) x := by
          rw [hpsi₁]; simp only [Phi, labeledA_labeledAInv']
        have hx₂ : labeledA (placeEquiv F ζ hζ) (e₂.arrow.psi x) =
            (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) • labeledA (placeEquiv F ζ hζ) x := by
          rw [hpsi₂]; simp only [Phi, labeledA_labeledAInv']
        have hgc : ((γ₂ * γ₁⁻¹ : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H
            (cover.chart n).component) : KPCuspArithmetic.PGL2 F) *
            (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F) =
            (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, hγ₂coe, hγ₁coe]
          group
        have hstab : γ₂ * γ₁⁻¹ ∈ (cover.chart n).Isotropy := by
          apply shrunkChart_separated (cover.chart n) (γ₂ * γ₁⁻¹)
          · exact e₁.target_shrinking hψ
          · have hstep : ((γ₂ * γ₁⁻¹ : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H
                (cover.chart n).component) : KPCuspArithmetic.PGL2 F) •
                labeledA (placeEquiv F ζ hζ) (e₁.arrow.psi x) ∈ (cover.chart n).domain := by
              rw [hx₁, ← mul_smul, hgc, ← hx₂]
              exact e₂.target_shrinking hφ
            rw [show (γ₂ * γ₁⁻¹) • labeledA (placeEquiv F ζ hζ) (e₁.arrow.psi x) =
                ((γ₂ * γ₁⁻¹ : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H
                  (cover.chart n).component) : KPCuspArithmetic.PGL2 F) •
                  labeledA (placeEquiv F ζ hζ) (e₁.arrow.psi x) from rfl]
            exact hstep
        have hcmp₁ : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ₁ *
            (H.atlas U).representative (cover.chart n).component =
          KPCuspGenuineMonodromy.central F ζ hζ r₁⁻¹ *
            (H.atlas U).representative (cover.chart n).component *
            ((castArrow h₁ e₁.arrow).levelLift).val := by
          rw [hγ₁def, hr₁def]
          exact arrow_finite_comparison_index_cast h₁ e₁.arrow
        have hcmp₂ : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ₂ *
            (H.atlas U).representative (cover.chart n).component =
          KPCuspGenuineMonodromy.central F ζ hζ r₂⁻¹ *
            (H.atlas U).representative (cover.chart n).component *
            ((castArrow h₂ e₂.arrow).levelLift).val := by
          rw [hγ₂def, hr₂def]
          exact arrow_finite_comparison_index_cast h₂ e₂.arrow
        have hfin : ∃ u : U.toOpenSubgroup,
            KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (γ₂ * γ₁⁻¹) *
              (H.atlas U).representative (cover.chart n).component =
            KPCuspGenuineMonodromy.central F ζ hζ (r₂ * r₁⁻¹)⁻¹ *
              (H.atlas U).representative (cover.chart n).component * u.val := by
          obtain ⟨w₁, hw₁⟩ := comparison_inv (R := R) (P := P) (H := H)
            (i := (cover.chart n).component)
            ((H.atlas U).representative (cover.chart n).component) γ₁ r₁⁻¹
            ((castArrow h₁ e₁.arrow).levelLift) hcmp₁
          obtain ⟨w, hw⟩ := comparison_mul (R := R) (P := P) (H := H)
            (i := (cover.chart n).component)
            ((H.atlas U).representative (cover.chart n).component) γ₂ γ₁⁻¹ r₂⁻¹ r₁
            ((castArrow h₂ e₂.arrow).levelLift) w₁ hcmp₂ hw₁
          refine ⟨w, ?_⟩
          rw [hw]
          rw [show (r₂ * r₁⁻¹)⁻¹ = r₂⁻¹ * r₁ from by rw [mul_inv_rev, inv_inv]; exact mul_comm _ _]
        let δ : Gamma (cover.chart n) := ⟨(⟨γ₂ * γ₁⁻¹, hstab⟩, r₂ * r₁⁻¹), hfin⟩
        have hδval : ((δ.val.1.val : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H
            (cover.chart n).component) : KPCuspArithmetic.PGL2 F) =
            (γ₂ : KPCuspArithmetic.PGL2 F) * (γ₁ : KPCuspArithmetic.PGL2 F)⁻¹ := rfl
        set E₁ : Arrow (h₁ ▸ isotropyChart a) (isotropyChart (cover.chart n)) :=
          (targetChart_cast a (cover.chart n) h₁) ▸ (castArrow h₁ e₁.arrow) with hE₁def
        have hE₁γ : E₁.gamma = γ₁ := by
          rw [hE₁def, hγ₁def]
          exact arrow_gamma_chart_cast (targetChart_cast a (cover.chart n) h₁)
            (castArrow h₁ e₁.arrow)
        have hE₁root : E₁.root = r₁ := by
          rw [hE₁def, hr₁def]
          exact arrow_root_chart_cast (targetChart_cast a (cover.chart n) h₁)
            (castArrow h₁ e₁.arrow)
        have hE₁psi : E₁.psi = e₁.arrow.psi := by
          rw [hE₁def, arrow_psi_chart_cast, arrow_psi_index_cast]
        have hxE₁ : x ∈ E₁.domain := by
          rw [hE₁def, arrow_domain_chart_cast, arrow_domain_index_cast]
          exact hψ
        have htarget : E₁.psi x ∈ (isotropyArrow (cover.chart n) δ).domain := by
          rw [hE₁psi]
          exact omega_subset_larger (cover.chart n) (e₁.target_shrinking hψ)
        have hy : e₁.arrow.psi x ∈ omega (cover.chart n) := e₁.target_shrinking hψ
        have hTE₁ : T E₁ x hxE₁ = T e₁.arrow x hψ := by
          apply T_eq_of_twistedOperator
          rw [twistedOperator_eq_Op (cast_lifted_places h₁ (isotropyChart a) rfl)
                (cast_lifted_rep h₁ (isotropyChart a) rfl)
                (cast_lifted_splitting h₁ (isotropyChart a) rfl) rfl rfl rfl E₁ x,
              twistedOperator_eq_Op rfl rfl rfl
                (targetChart_places a (cover.chart n) h₁)
                (targetChart_rep a (cover.chart n) h₁)
                (targetChart_splitting a (cover.chart n) h₁) e₁.arrow x,
              hE₁γ, hE₁root, hγ₁coe, hr₁]
        have hcompγ : ((comp (isotropyArrow (cover.chart n) δ) E₁).gamma :
            KPCuspArithmetic.PGL2 F) = (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) := by
          show ((isotropyArrow (cover.chart n) δ).gamma : KPCuspArithmetic.PGL2 F) *
            (E₁.gamma : KPCuspArithmetic.PGL2 F) = _
          rw [hE₁γ, hγ₁coe]
          change ((δ.val.1.val : KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H
            (cover.chart n).component) : KPCuspArithmetic.PGL2 F) *
            (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F) = (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F)
          rw [hδval, hγ₁coe, hγ₂coe]
          group
        have hcomp_root : (comp (isotropyArrow (cover.chart n) δ) E₁).root =
            e₂.arrow.root := by
          show (r₂ * r₁⁻¹) * E₁.root = e₂.arrow.root
          rw [hE₁root, hr₂, hr₁]
          group
        have hT₂ : T e₂.arrow x hφ =
            T (comp (isotropyArrow (cover.chart n) δ) E₁) x ⟨hxE₁, htarget⟩ := by
          apply T_eq_of_twistedOperator
          rw [twistedOperator_eq_Op rfl rfl rfl
                (targetChart_places a (cover.chart n) h₂)
                (targetChart_rep a (cover.chart n) h₂)
                (targetChart_splitting a (cover.chart n) h₂) e₂.arrow x,
              twistedOperator_eq_Op (cast_lifted_places h₁ (isotropyChart a) rfl)
                (cast_lifted_rep h₁ (isotropyChart a) rfl)
                (cast_lifted_splitting h₁ (isotropyChart a) rfl) rfl rfl rfl
                (comp (isotropyArrow (cover.chart n) δ) E₁) x,
              hcompγ, hcomp_root]
        have hδpsi : (isotropyArrow (cover.chart n) δ).psi (e₁.arrow.psi x) =
            e₂.arrow.psi x := by
          have h1 : (isotropyArrow (cover.chart n) δ).psi =
              Phi ζ hζ (δ.val.1.val : KPCuspArithmetic.PGL2 F) :=
            arrow_psi_eq_Phi rfl rfl rfl rfl (isotropyArrow (cover.chart n) δ)
          rw [h1, hδval, hγ₁coe, hγ₂coe, congrFun hpsi₁ x]
          rw [← Phi_mul ζ hζ
            ((e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) *
              (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F)⁻¹)
            (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F) x]
          rw [show (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) *
              (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F)⁻¹ *
              (e₁.arrow.gamma : KPCuspArithmetic.PGL2 F) =
              (e₂.arrow.gamma : KPCuspArithmetic.PGL2 F) from by group]
          rw [← congrFun hpsi₂ x]
        have hequiv := hf n δ (e₁.arrow.psi x) hy
        rw [hδpsi] at hequiv
        have hcomp := T_comp (isotropyArrow (cover.chart n) δ) E₁ x hxE₁ htarget
        have hTδ : T (isotropyArrow (cover.chart n) δ) (E₁.psi x) htarget =
            T (isotropyArrow (cover.chart n) δ) (e₁.arrow.psi x)
              (omega_subset_larger (cover.chart n) hy) := by
          have hxeq : E₁.psi x = e₁.arrow.psi x := congrFun hE₁psi x
          apply LinearIsometryEquiv.ext
          intro v
          change twistedOperator (isotropyArrow (cover.chart n) δ) (E₁.psi x) v =
            twistedOperator (isotropyArrow (cover.chart n) δ) (e₁.arrow.psi x) v
          rw [hxeq]
        rw [hT₂, hcomp, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
          hTδ, hequiv, LinearIsometryEquiv.symm_apply_apply, hTE₁]

  refine ⟨hCI, ?_, ?_, ?_, ?_, ?_⟩

  ·
    intro n a b θ ψ x hθ hψ
    rw [T_comp ψ θ x hθ hψ, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  ·
    intro a b n θ φ ψ x hθ hφ hψ
    cases θ with
    | none => exact hθ.elim
    | some eθ =>
      cases φ with
      | none => exact hφ.elim
      | some eφ =>
        cases ψ with
        | none => exact hψ.elim
        | some eψ =>
          dsimp only [inverseTransport, Branch.transport, Branch.psi, Branch.domain] at *
          have hθc : a.component = b.component := eθ.component_eq
          have hψc : b.component = (cover.chart n).component := eψ.component_eq
          have hGc : a.component = (cover.chart n).component := hθc.trans hψc
          have hGt : hθc.symm ▸ targetChart b (cover.chart n) hψc =
              targetChart a (cover.chart n) hGc := by
            unfold targetChart
            exact eqRec_trans_symm hθc hψc (isotropyChart (cover.chart n))
          let Eψ' : Arrow (targetChart a b hθc)
              (hθc.symm ▸ targetChart b (cover.chart n) hψc) :=
            (show targetChart a b hθc = hθc.symm ▸ isotropyChart b from rfl) ▸
              (castArrow hθc.symm eψ.arrow)
          let C : Arrow (isotropyChart a)
              (hθc.symm ▸ targetChart b (cover.chart n) hψc) :=
            comp Eψ' eθ.arrow
          let Garrow : Arrow (isotropyChart a) (targetChart a (cover.chart n) hGc) :=
            hGt ▸ C
          have hψ' : eθ.arrow.psi x ∈ Eψ'.domain := by
            show eθ.arrow.psi x ∈ (castArrow hθc.symm eψ.arrow).domain
            rw [arrow_domain_index_cast]
            exact hψ
          have hxC : x ∈ C.domain := by
            show x ∈ eθ.arrow.domain ∩ eθ.arrow.psi ⁻¹' Eψ'.domain
            exact ⟨hθ, hψ'⟩
          have hxG : x ∈ Garrow.domain := by
            rw [arrow_domain_chart_cast hGt C]
            exact hxC
          have Gdom : Garrow.domain =
              eθ.arrow.domain ∩ eθ.arrow.psi ⁻¹' eψ.arrow.domain := by
            rw [arrow_domain_chart_cast hGt C]
            show eθ.arrow.domain ∩ eθ.arrow.psi ⁻¹' Eψ'.domain = _
            rw [show Eψ'.domain = (castArrow hθc.symm eψ.arrow).domain from rfl,
              arrow_domain_index_cast hθc.symm eψ.arrow]
          have Gpsi : Garrow.psi = eψ.arrow.psi ∘ eθ.arrow.psi := by
            rw [arrow_psi_chart_cast hGt C]
            show (comp Eψ' eθ.arrow).psi = _
            rw [KPContCotangentActualGroupoidIdentities.comp_psi,
              show Eψ'.psi = (castArrow hθc.symm eψ.arrow).psi from rfl,
              arrow_psi_index_cast hθc.symm eψ.arrow]
          have Ggamma : (Garrow.gamma : KPCuspArithmetic.PGL2 F) =
              (eψ.arrow.gamma : KPCuspArithmetic.PGL2 F) *
                (eθ.arrow.gamma : KPCuspArithmetic.PGL2 F) := by
            rw [arrow_gamma_chart_cast hGt C]
            show (Eψ'.gamma : KPCuspArithmetic.PGL2 F) *
              (eθ.arrow.gamma : KPCuspArithmetic.PGL2 F) = _
            rw [show (Eψ'.gamma : KPCuspArithmetic.PGL2 F) =
                  ((castArrow hθc.symm eψ.arrow).gamma : KPCuspArithmetic.PGL2 F)
                  from rfl,
              arrow_gamma_index_cast hθc.symm eψ.arrow]
          have Groot : Garrow.root = eψ.arrow.root * eθ.arrow.root := by
            rw [arrow_root_chart_cast hGt C]
            show Eψ'.root * eθ.arrow.root = _
            rw [show Eψ'.root = (castArrow hθc.symm eψ.arrow).root from rfl,
              arrow_root_index_cast hθc.symm eψ.arrow]
          have hTψ' : T Eψ' (eθ.arrow.psi x) hψ' =
              T eψ.arrow (eθ.arrow.psi x) hψ := by
            apply T_eq_of_twistedOperator
            rw [twistedOperator_eq_Op (targetChart_places a b hθc) (targetChart_rep a b hθc)
                  (targetChart_splitting a b hθc)
                  (cast_lifted_places hθc.symm (targetChart b (cover.chart n) hψc)
                    (targetChart_places b (cover.chart n) hψc))
                  (cast_lifted_rep hθc.symm (targetChart b (cover.chart n) hψc)
                    (targetChart_rep b (cover.chart n) hψc))
                  (cast_lifted_splitting hθc.symm (targetChart b (cover.chart n) hψc)
                    (targetChart_splitting b (cover.chart n) hψc)) Eψ' (eθ.arrow.psi x),
                twistedOperator_eq_Op rfl rfl rfl
                  (targetChart_places b (cover.chart n) hψc)
                  (targetChart_rep b (cover.chart n) hψc)
                  (targetChart_splitting b (cover.chart n) hψc) eψ.arrow (eθ.arrow.psi x),
                show (Eψ'.gamma : KPCuspArithmetic.PGL2 F) =
                  ((castArrow hθc.symm eψ.arrow).gamma : KPCuspArithmetic.PGL2 F) from rfl,
                arrow_gamma_index_cast hθc.symm eψ.arrow,
                show Eψ'.root = (castArrow hθc.symm eψ.arrow).root from rfl,
                arrow_root_index_cast hθc.symm eψ.arrow]
          have hTcomp : T C x hxC =
              (T eθ.arrow x hθ).trans (T Eψ' (eθ.arrow.psi x) hψ') := by
            rw [T_domain_irrel C x hxC ⟨hθ, hψ'⟩]
            exact T_comp Eψ' eθ.arrow x hθ hψ'
          have hTC : T Garrow x hxG = T C x hxC := by
            apply T_eq_of_twistedOperator
            rw [twistedOperator_eq_Op rfl rfl rfl
                  (targetChart_places a (cover.chart n) hGc)
                  (targetChart_rep a (cover.chart n) hGc)
                  (targetChart_splitting a (cover.chart n) hGc) Garrow x,
                twistedOperator_eq_Op rfl rfl rfl
                  (cast_lifted_places hθc.symm (targetChart b (cover.chart n) hψc)
                    (targetChart_places b (cover.chart n) hψc))
                  (cast_lifted_rep hθc.symm (targetChart b (cover.chart n) hψc)
                    (targetChart_rep b (cover.chart n) hψc))
                  (cast_lifted_splitting hθc.symm (targetChart b (cover.chart n) hψc)
                    (targetChart_splitting b (cover.chart n) hψc)) C x,
                arrow_gamma_chart_cast hGt C, arrow_root_chart_cast hGt C]
          have hTG : T Garrow x hxG =
              (T eθ.arrow x hθ).trans (T eψ.arrow (eθ.arrow.psi x) hψ) := by
            rw [hTC, hTcomp, hTψ']
          let G : ActualBranch a (cover.chart n) :=
            { component_eq := hGc
              arrow := hGt ▸ C
              source_shrinking := by
                intro y hy
                rw [Gdom] at hy
                exact eθ.source_shrinking hy.1
              target_shrinking := by
                intro y hy
                rw [Gdom] at hy
                rw [Gpsi, Function.comp_apply]
                exact eψ.target_shrinking hy.2
              target_larger := by
                intro y hy
                rw [Gdom] at hy
                rw [Gpsi, Function.comp_apply]
                exact eψ.target_larger hy.2 }
          have key := hCI a n (some G) (some eφ) x hxG hφ
          dsimp only [inverseTransport, Branch.transport, Branch.psi, Branch.domain] at key
          rw [show Garrow.psi x = eψ.arrow.psi (eθ.arrow.psi x) from congrFun Gpsi x,
            hTG] at key
          have hkey := congrArg (T eθ.arrow x hθ) key
          rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
            LinearIsometryEquiv.apply_symm_apply] at hkey
          exact hkey

  ·
    intro n y hy
    rw [KPContCotangentActualGroupoidIdentities.identity_psi, T_identity]
    rfl
  ·
    intro n y hy
    rw [mem_Fixed_iff]
    intro γ hγ
    have h := hf n γ y hy
    rw [show (isotropyArrow (cover.chart n) γ).psi y = y from hγ] at h
    exact h.symm
  ·
    intro n y hy hzero
    have hmem : f n y ∈ Fixed (cover.chart n) y (omega_subset_larger (cover.chart n) hy) := by
      rw [mem_Fixed_iff]
      intro γ hγ
      have h := hf n γ y hy
      rw [show (isotropyArrow (cover.chart n) γ).psi y = y from hγ] at h
      exact h.symm
    rw [hzero] at hmem
    simpa using hmem

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.EquivariantBorelGluing
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentExactMeasurableGluing

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking KPContActualCotangentBorelRefinement
open KPContActualCotangentBorelOverlapDescent KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContActualCotangentTransportChoiceAlgebra
open KPContActualCotangentMeasurableFamilies

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

abbrev SequenceFields (cover : CountableCover F ζ hζ U R P H) :=
  ∀ n : ℕ, omega (cover.chart n) → E F

def ambientSequence (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (n : ℕ) (x : KPContCotangentActualOverlap.M F) : E F :=
  if hx : x ∈ omega (cover.chart n) then f n ⟨x, hx⟩ else 0

def IsPieceSequence (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) : Prop :=
  (∀ n, Measurable (f n)) ∧
  (∀ n (y : omega (cover.chart n)),
    q (cover.chart n) y.val ∉ basePiece cover n → f n y = 0) ∧
  EquivariantSequence cover (ambientSequence cover f)

 lemma ambientSequence_zero (cover : CountableCover F ζ hζ U R P H) :
    ambientSequence cover (0 : SequenceFields cover) = fun _ _ => (0 : E F) := by
  funext n x
  by_cases hx : x ∈ omega (cover.chart n) <;> simp [ambientSequence, hx]

 lemma ambientSequence_add (cover : CountableCover F ζ hζ U R P H)
    (f g : SequenceFields cover) :
    ambientSequence cover (f + g) = ambientSequence cover f + ambientSequence cover g := by
  funext n x
  by_cases hx : x ∈ omega (cover.chart n) <;> simp [ambientSequence, hx]

 lemma ambientSequence_smul (cover : CountableCover F ζ hζ U R P H)
    (c : ℂ) (f : SequenceFields cover) :
    ambientSequence cover (c • f) = c • ambientSequence cover f := by
  funext n x
  by_cases hx : x ∈ omega (cover.chart n) <;> simp [ambientSequence, hx]

def pieceSequenceSubmodule (cover : CountableCover F ζ hζ U R P H) :
    Submodule ℂ (SequenceFields cover) where
  carrier := {f | IsPieceSequence cover f}
  zero_mem' := by
    refine ⟨fun n => measurable_zero, fun n y hy => rfl, ?_⟩
    rw [ambientSequence_zero]
    intro n γ y hy
    simp
  add_mem' := fun {f g} hf hg => by
    obtain ⟨hf1, hf2, hf3⟩ := hf
    obtain ⟨hg1, hg2, hg3⟩ := hg
    refine ⟨fun n => (hf1 n).add (hg1 n), ?_, ?_⟩
    · intro n y hy
      simp only [Pi.add_apply]
      rw [hf2 n y hy, hg2 n y hy, add_zero]
    · rw [ambientSequence_add]
      intro n γ y hy
      simp only [Pi.add_apply]
      rw [hf3 n γ y hy, hg3 n γ y hy, map_add]
  smul_mem' := fun c {f} hf => by
    obtain ⟨hf1, hf2, hf3⟩ := hf
    refine ⟨fun n => (hf1 n).const_smul c, ?_, ?_⟩
    · intro n y hy
      simp only [Pi.smul_apply]
      rw [hf2 n y hy, smul_zero]
    · rw [ambientSequence_smul]
      intro n γ y hy
      simp only [Pi.smul_apply]
      rw [hf3 n γ y hy, map_smul]

abbrev PieceSequence (cover : CountableCover F ζ hζ U R P H) :=
  ↥(pieceSequenceSubmodule cover)

def enumeration (cover : CountableCover F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (n : ℕ) :
    KPContCotangentCorrectedNullEquivalence.NonsingularEnumeration2 a (cover.chart n) :=
  Classical.choice ((kp_cont_actual_cotangent_borel_overlap_descent
    F ζ hζ R.adelicHaar R.adelic_isHaar U R rfl P H cover ℂ a).1 n)

def cell (cover : CountableCover F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (n k : ℕ) : Set (KPContCotangentActualOverlap.M F) :=
  q a ⁻¹' basePiece cover n ∩
    disjointed (fun j => ((enumeration cover a n).branch j).domain) k

theorem cell_subset_domain (cover : CountableCover F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (n k : ℕ) :
    cell cover a n k ⊆ ((enumeration cover a n).branch k).domain := by
  intro x hx
  exact disjointed_subset (fun j => ((enumeration cover a n).branch j).domain) k hx.2

theorem cell_subset_omega (cover : CountableCover F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (n k : ℕ) :
    cell cover a n k ⊆ omega a := by
  exact (cell_subset_domain cover a n k).trans
    ((enumeration cover a n).properties k).source_subset

structure PartitionProperties (cover : CountableCover F ζ hζ U R P H) : Prop where
  measurable : ∀ a n k, MeasurableSet (cell cover a n k)
  disjoint : ∀ a, Pairwise (fun i j : ℕ × ℕ =>
    Disjoint (cell cover a i.1 i.2) (cell cover a j.1 j.2))
  covers : ∀ a, (⋃ i : ℕ × ℕ, cell cover a i.1 i.2) = omega a

 lemma continuous_labeledA_placeEquiv :
    Continuous (labeledA (placeEquiv F ζ hζ)) := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous

private lemma measurable_q (a : ShrunkChart F ζ hζ U R P H) : Measurable (q a) := by
  have hcm : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
        (H.atlas U).components ∘ Sigma.mk a.component := by
      funext x; exact ((H.atlas U).components_formula a.component x).symm
    rw [he]
    exact ((H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk).continuous
  have hproj : Measurable (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    measurable_quotient_mk''
  have hcomp : q a = KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      ∘ KPCuspSiegel.projection F (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
      ∘ labeledA (placeEquiv F ζ hζ) := rfl
  rw [hcomp]
  exact hcm.measurable.comp (hproj.comp continuous_labeledA_placeEquiv.measurable)

theorem partition_properties (cover : CountableCover F ζ hζ U R P H) :
    PartitionProperties cover := by
  classical
  have hbase := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  refine ⟨?_, ?_, ?_⟩
  · intro a n k
    exact ((measurable_q a) (hbase.base_measurable n)).inter
      (MeasurableSet.disjointed
        (fun j => ((enumeration cover a n).properties j).source_open.measurableSet) k)
  · intro a i j hij
    by_cases hn : i.1 = j.1
    · rw [hn]
      by_cases hk : i.2 = j.2
      · exact absurd (Prod.ext hn hk) hij
      · refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
        exact disjoint_disjointed
          (fun k => ((enumeration cover a j.1).branch k).domain) hk
    · refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
      exact Disjoint.preimage (q a) (hbase.pairwise_disjoint hn)
  · intro a
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact cell_subset_omega cover a i.1 i.2 hi
    · intro x hx
      have hxmem : q a x ∈ ⋃ n, basePiece cover n := by
        rw [hbase.covers]; exact Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxmem
      have hcov : x ∈ ⋃ k, ((enumeration cover a n).branch k).domain := by
        rw [(enumeration cover a n).covers]
        exact ⟨hx, hbase.base_subset n hn⟩
      have hcov' : x ∈ ⋃ k,
          disjointed (fun j => ((enumeration cover a n).branch j).domain) k := by
        rwa [iUnion_disjointed]
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hcov'
      exact Set.mem_iUnion.mpr ⟨(n, k), hn, hk⟩

private lemma T_apply_twisted {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (v : E F) :
    T ψ x hx v = twistedOperator ψ x v :=
  congrArg (fun (f : E F →L[ℂ] E F) => f v) (T_toContinuousLinearMap ψ x hx)

private lemma T_congr {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (h1 h2 : x ∈ ψ.domain) :
    T ψ x h1 = T ψ x h2 := by
  apply LinearIsometryEquiv.ext
  intro v
  rfl

private lemma T_symm_coord {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (w : E F)
    (k : Fin (d F) × Fin 3) :
    (T ψ x hx).symm w k =
      inner ℂ (twistedOperator ψ x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)) w := by
  have hb : T ψ x hx (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)
      = twistedOperator ψ x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k) :=
    T_apply_twisted ψ x hx _
  have h1 : (T ψ x hx).symm w k
      = inner ℂ ((EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k)) ((T ψ x hx).symm w) := by
    simpa using (EuclideanSpace.basisFun_inner (ι := Fin (d F) × Fin 3) (𝕜 := ℂ)
      ((T ψ x hx).symm w) k).symm
  rw [h1, ← inner_conj_symm]
  conv_lhs =>
    rw [← (T ψ x hx).symm_apply_apply (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k),
      LinearIsometryEquiv.inner_map_map (T ψ x hx).symm w
        (T ψ x hx (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℂ k))]
  rw [inner_conj_symm, hb]

private lemma measurable_ambientSequence (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (hf : IsPieceSequence cover f) (n : ℕ) :
    Measurable (ambientSequence cover f n) := by
  have hω : MeasurableSet (omega (cover.chart n)) := by
    rw [KPContCotangentOverlapRationalBranches.omega]
    exact ((continuous_labeledA_placeEquiv (F := F) (ζ := ζ) (hζ := hζ)).isOpen_preimage _
      (cover.chart n).domain_open).measurableSet
  exact Measurable.dite (hf.1 n) measurable_const hω

def cellIndex (cover : CountableCover F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (x : omega a) : ℕ × ℕ :=
  Classical.choose (show ∃ i : ℕ × ℕ, x.val ∈ cell cover a i.1 i.2 from by
    have hx : x.val ∈ ⋃ i : ℕ × ℕ, cell cover a i.1 i.2 := by
      rw [(partition_properties cover).covers a]
      exact x.property
    exact Set.mem_iUnion.mp hx)

theorem cellIndex_mem (cover : CountableCover F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (x : omega a) :
    x.val ∈ cell cover a (cellIndex cover a x).1 (cellIndex cover a x).2 := by
  classical
  unfold cellIndex
  exact Classical.choose_spec (show ∃ i : ℕ × ℕ, x.val ∈ cell cover a i.1 i.2 from by
    have hx : x.val ∈ ⋃ i : ℕ × ℕ, cell cover a i.1 i.2 := by
      rw [(partition_properties cover).covers a]
      exact x.property
    exact Set.mem_iUnion.mp hx)

def rawG (cover : CountableCover F ζ hζ U R P H) (f : SequenceFields cover) :
    ChartFields F ζ hζ U R P H := fun a x =>
  let i := cellIndex cover a x
  inverseTransport ((enumeration cover a i.1).branch i.2)
    (ambientSequence cover f i.1) x.val
    (cell_subset_domain cover a i.1 i.2 (cellIndex_mem cover a x))

private lemma rawG_cell (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (a : ShrunkChart F ζ hζ U R P H)
    (n k : ℕ) (x : omega a) (hx : x.val ∈ cell cover a n k) :
    rawG cover f a x = inverseTransport ((enumeration cover a n).branch k)
      (ambientSequence cover f n) x.val (cell_subset_domain cover a n k hx) := by
  have hi : cellIndex cover a x = (n, k) := by
    by_contra hne
    have hd := (partition_properties cover).disjoint a hne
    exact Set.disjoint_left.mp hd (cellIndex_mem cover a x) hx
  let v (i : ℕ × ℕ) : E F := if h : x.val ∈ cell cover a i.1 i.2 then
    inverseTransport ((enumeration cover a i.1).branch i.2)
      (ambientSequence cover f i.1) x.val (cell_subset_domain cover a i.1 i.2 h) else 0
  have hv : rawG cover f a x = v (cellIndex cover a x) := by
    simp only [v, dif_pos (cellIndex_mem cover a x)]
    rfl
  rw [hv, hi]
  exact (dif_pos hx)

private lemma measurable_inverseTransport (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (hf : IsPieceSequence cover f)
    (a : ShrunkChart F ζ hζ U R P H) (n k : ℕ) :
    Measurable (fun x : ((enumeration cover a n).branch k).domain =>
      inverseTransport ((enumeration cover a n).branch k)
        (ambientSequence cover f n) x.val x.property) := by
  let e := (enumeration cover a n).branch k
  have hp := (enumeration cover a n).properties k
  change Measurable (fun x : e.domain => inverseTransport e (ambientSequence cover f n) x.val x.property)
  cases he : e with
  | none =>
    change Measurable (fun x : (∅ : Set (KPContCotangentActualOverlap.M F)) => _)
    exact Subsingleton.measurable
  | some e' =>
    change Measurable (fun x : e'.arrow.domain =>
      (T e'.arrow x.val x.property).symm (ambientSequence cover f n (e'.arrow.psi x.val)))
    have hψ : Continuous (fun x : e'.arrow.domain => e'.arrow.psi x.val) := by
      have hs : ContinuousOn e.psi e.domain := hp.smooth.continuousOn
      rw [he] at hs
      exact continuousOn_iff_continuous_restrict.mp hs
    have ht : Continuous (fun x : e'.arrow.domain => twistedOperator e'.arrow x.val) :=
      continuousOn_iff_continuous_restrict.mp (smooth_operators e'.arrow).2.continuousOn
    suffices hm : Measurable (fun x : e'.arrow.domain =>
        WithLp.ofLp ((T e'.arrow x.val x.property).symm
          (ambientSequence cover f n (e'.arrow.psi x.val)))) from
      (WithLp.measurable_toLp 2 _).comp hm
    apply measurable_pi_iff.mpr
    intro j
    have hcoord : (fun x : e'.arrow.domain =>
        (T e'.arrow x.val x.property).symm (ambientSequence cover f n (e'.arrow.psi x.val)) j) =
        (fun x : e'.arrow.domain => inner ℂ
          (twistedOperator e'.arrow x.val (EuclideanSpace.basisFun _ ℂ j))
          (ambientSequence cover f n (e'.arrow.psi x.val))) := by
      funext x
      exact T_symm_coord e'.arrow x.val x.property _ j
    rw [hcoord]
    exact (ht.clm_apply continuous_const).measurable.inner
      ((measurable_ambientSequence cover f hf n).comp hψ.measurable)

private lemma measurable_rawG (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (hf : IsPieceSequence cover f)
    (a : ShrunkChart F ζ hζ U R P H) : Measurable (rawG cover f a) := by
  intro s hs
  have heq : (rawG cover f a) ⁻¹' s = ⋃ i : ℕ × ℕ,
      Subtype.val ⁻¹' cell cover a i.1 i.2 ∩ (rawG cover f a) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨cellIndex cover a x, cellIndex_mem cover a x, h⟩,
      fun ⟨_, _, h⟩ => h⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  let c : Set (omega a) := Subtype.val ⁻¹' cell cover a i.1 i.2
  have hc : MeasurableSet c := measurable_subtype_coe ((partition_properties cover).measurable a i.1 i.2)
  have hm : Measurable (fun x : c => rawG cover f a x.val) := by
    have hinc : Measurable (fun x : c =>
        (⟨x.val.val, cell_subset_domain cover a i.1 i.2 x.property⟩ :
          ((enumeration cover a i.1).branch i.2).domain)) :=
      (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have h := (measurable_inverseTransport cover f hf a i.1 i.2).comp hinc
    convert h using 1
    funext x
    exact rawG_cell cover f a i.1 i.2 x.val x.property
  have himg := MeasurableSet.subtype_image hc (hm hs)
  have hset : ((↑) : c → omega a) '' ((fun x : c => rawG cover f a x.val) ⁻¹' s) =
      c ∩ (rawG cover f a) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hsx⟩
      exact ⟨⟨x, hx⟩, hsx, rfl⟩
  rwa [hset] at himg

private lemma q_actualBranch {a b : ShrunkChart F ζ hζ U R P H}
    (e : ActualBranch a b) (x : KPContCotangentActualOverlap.M F) : q b (e.arrow.psi x) = q a x := by
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  rcases e with ⟨h, e, hs, ht, hl⟩
  dsimp at h
  subst j
  unfold KPContCotangentOverlapRationalBranches.q
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  simp only [Arrow.psi, coordinateMap, targetChart, isotropyChart,
    ChartKind.representative, inv_one, one_mul, mul_one]
  have ha (v : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) v) = v := by
    funext k
    simp [labeledA, labeledAInv]
  rw [ha]
  apply Quotient.sound
  exact ⟨e.gamma, rfl⟩

private lemma cellIndex_fst (cover : CountableCover F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (x : omega a) (n : ℕ)
    (hx : q a x.val ∈ basePiece cover n) : (cellIndex cover a x).1 = n := by
  by_contra hne
  have hb := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  exact Set.disjoint_left.mp (hb.pairwise_disjoint hne) (cellIndex_mem cover a x).1 hx

private lemma rawG_at_branch (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (hf : IsPieceSequence cover f)
    (a : ShrunkChart F ζ hζ U R P H) (n : ℕ)
    (e : Branch a (cover.chart n)) (x : omega a) (hx : x.val ∈ e.domain)
    (hn : q a x.val ∈ basePiece cover n) :
    rawG cover f a x = inverseTransport e (ambientSequence cover f n) x.val hx := by
  have hn' := cellIndex_fst cover a x n hn
  have hc : x.val ∈ cell cover a n (cellIndex cover a x).2 := by
    rw [← hn']; exact cellIndex_mem cover a x
  rw [rawG_cell cover f a n (cellIndex cover a x).2 x hc]
  exact (kp_cont_actual_cotangent_transport_choice_algebra F ζ hζ
    R.adelicHaar R.adelic_isHaar U R rfl P H cover _ hf.2.2).choice_independent
      a n _ e x.val _ hx

private lemma rawG_overlap (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (hf : IsPieceSequence cover f)
    (a b : ShrunkChart F ζ hζ U R P H) (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain) :
    rawG cover f b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
      T e.arrow x hx (rawG cover f a ⟨x, e.source_shrinking hx⟩) := by
  let y : omega b := ⟨e.arrow.psi x, e.target_shrinking hx⟩
  let j := cellIndex cover b y
  have hj := cellIndex_mem cover b y
  have hn : q a x ∈ basePiece cover j.1 := by
    rw [← q_actualBranch e x]
    exact hj.1
  let z : omega a := ⟨x, e.source_shrinking hx⟩
  have hz : (cellIndex cover a z).1 = j.1 := cellIndex_fst cover a z j.1 hn
  have hc : x ∈ cell cover a j.1 (cellIndex cover a z).2 := by
    rw [← hz]; exact cellIndex_mem cover a z
  rw [rawG_cell cover f a j.1 (cellIndex cover a z).2 z hc]
  change inverseTransport ((enumeration cover b j.1).branch j.2)
      (ambientSequence cover f j.1) (e.arrow.psi x) _ = _
  exact (kp_cont_actual_cotangent_transport_choice_algebra F ζ hζ
    R.adelicHaar R.adelic_isHaar U R rfl P H cover _ hf.2.2).mixed_charts
      a b j.1 (some e) _ _ x hx (cell_subset_domain cover a _ _ hc)
        (cell_subset_domain cover b _ _ hj)

 def isotropyBranch (a : ShrunkChart F ζ hζ U R P H) (γ : Gamma a) :
    ActualBranch a a where
  component_eq := rfl
  arrow := { isotropyArrow a γ with
    domain := omega a
    isOpen_domain := by
      exact (continuous_labeledA_placeEquiv.isOpen_preimage _ a.domain_open)
    source := KPContActualCotangentMeasurableFamilies.omega_subset_larger a
    target := fun x hx => (isotropyArrow a γ).target
      (KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx) }
  source_shrinking := Set.Subset.refl _
  target_shrinking := fun x hx => isotropy_mem a γ x hx
  target_larger := fun x hx => (isotropyArrow a γ).target
    (KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx)

theorem rawG_isMeasurableCotangentFamily
    (cover : CountableCover F ζ hζ U R P H) (f : SequenceFields cover)
    (hf : IsPieceSequence cover f) : IsMeasurableCotangentFamily (rawG cover f) := by
  refine ⟨measurable_rawG cover f hf, ?_, rawG_overlap cover f hf⟩
  intro a γ x hx
  have h := rawG_overlap cover f hf a a (isotropyBranch a γ) x hx
  convert h using 1
  · rfl
  · apply congrArg (fun t : E F ≃ₗᵢ[ℂ] E F => t (rawG cover f a ⟨x, hx⟩))
    apply LinearIsometryEquiv.ext
    intro v
    rfl

def G (cover : CountableCover F ζ hζ U R P H) (f : PieceSequence cover) :
    MeasurableCotangentFamily F ζ hζ U R P H :=
  ⟨rawG cover f.val, rawG_isMeasurableCotangentFamily cover f.val f.property⟩

 def identityBranch (a : ShrunkChart F ζ hζ U R P H) : ActualBranch a a where
  component_eq := rfl
  arrow := { KPContCotangentActualOverlap.identity (isotropyChart a) with
    domain := omega a
    isOpen_domain := continuous_labeledA_placeEquiv.isOpen_preimage _ a.domain_open
    source := KPContActualCotangentMeasurableFamilies.omega_subset_larger a
    target := by
      intro x hx
      change (KPContCotangentActualOverlap.identity (isotropyChart a)).psi x ∈ (isotropyChart a).omega
      rw [KPContCotangentActualGroupoidIdentities.identity_psi]
      exact KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx }
  source_shrinking := Set.Subset.refl _
  target_shrinking := by
    intro x hx
    change (KPContCotangentActualOverlap.identity (isotropyChart a)).psi x ∈ omega a
    rwa [KPContCotangentActualGroupoidIdentities.identity_psi]
  target_larger := by
    intro x hx
    change (KPContCotangentActualOverlap.identity (isotropyChart a)).psi x ∈ (isotropyChart a).omega
    rw [KPContCotangentActualGroupoidIdentities.identity_psi]
    exact KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx

private lemma rawG_on_piece (cover : CountableCover F ζ hζ U R P H)
    (f : SequenceFields cover) (hf : IsPieceSequence cover f) (n : ℕ)
    (y : omega (cover.chart n)) (hy : q (cover.chart n) y.val ∈ basePiece cover n) :
    rawG cover f (cover.chart n) y = f n y := by
  rw [rawG_at_branch cover f hf (cover.chart n) n (some (identityBranch (cover.chart n)))
    y y.property hy]
  have ht : T (identityBranch (cover.chart n)).arrow y.val y.property =
      LinearIsometryEquiv.refl ℂ (E F) := by
    apply LinearIsometryEquiv.ext
    intro v
    have h := congrArg (fun t : E F ≃ₗᵢ[ℂ] E F => t v)
      (T_identity (isotropyChart (cover.chart n)) y.val
        (KPContActualCotangentMeasurableFamilies.omega_subset_larger _ y.property))
    exact h
  have hψ : (identityBranch (cover.chart n)).arrow.psi y.val = y.val :=
    congrFun (KPContCotangentActualGroupoidIdentities.identity_psi (isotropyChart (cover.chart n))) y.val
  simp only [inverseTransport, Branch.transport, Branch.psi, ht, hψ,
    ambientSequence, dif_pos y.property]
  rfl

structure Properties (cover : CountableCover F ζ hζ U R P H) : Prop where
  partition : PartitionProperties cover
  cell_formula : ∀ (f : PieceSequence cover)
    (a : ShrunkChart F ζ hζ U R P H) (n k : ℕ) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ cell cover a n k),
    coefficient (G cover f) a ⟨x, cell_subset_omega cover a n k hx⟩ =
      inverseTransport ((enumeration cover a n).branch k)
        (ambientSequence cover f.val n) x (cell_subset_domain cover a n k hx)
  every_arrow : ∀ (f : PieceSequence cover)
    (a : ShrunkChart F ζ hζ U R P H) (n : ℕ)
    (ψ : ActualBranch a (cover.chart n)) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ ψ.arrow.domain), q a x ∈ basePiece cover n →
    coefficient (G cover f) a ⟨x, ψ.source_shrinking hx⟩ =
      (T ψ.arrow x hx).symm (f.val n ⟨ψ.arrow.psi x, ψ.target_shrinking hx⟩)
  chart_measurable : ∀ (f : PieceSequence cover) a,
    Measurable (coefficient (G cover f) a)
  covariance : ∀ (f : PieceSequence cover)
    (a : ShrunkChart F ζ hζ U R P H) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ omega a),
    coefficient (G cover f) a
        ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ =
      T (isotropyArrow a γ) x
        (KPContActualCotangentMeasurableFamilies.omega_subset_larger a hx)
        (coefficient (G cover f) a ⟨x, hx⟩)
  overlap : ∀ (f : PieceSequence cover)
    (a b : ShrunkChart F ζ hζ U R P H) (θ : ActualBranch a b) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ θ.arrow.domain),
    coefficient (G cover f) b ⟨θ.arrow.psi x, θ.target_shrinking hx⟩ =
      T θ.arrow x hx (coefficient (G cover f) a ⟨x, θ.source_shrinking hx⟩)
  on_piece : ∀ (f : PieceSequence cover) (n : ℕ) (y : omega (cover.chart n)),
    q (cover.chart n) y.val ∈ basePiece cover n →
      coefficient (G cover f) (cover.chart n) y = f.val n y
  normSquare_on_piece : ∀ (f : PieceSequence cover) (n : ℕ)
    (y : omega (cover.chart n)), q (cover.chart n) y.val ∈ basePiece cover n →
      (normSquare (G cover f) (q (cover.chart n) y.val) : ℝ) = ‖f.val n y‖ ^ 2
  add : ∀ f g : PieceSequence cover, G cover (f + g) = G cover f + G cover g
  smul : ∀ (c : ℂ) (f : PieceSequence cover), G cover (c • f) = c • G cover f
  zero : G cover (0 : PieceSequence cover) = 0

private theorem properties (cover : CountableCover F ζ hζ U R P H) : Properties cover := by
  refine ⟨partition_properties cover, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f a n k x hx
    exact rawG_cell cover f.val a n k ⟨x, cell_subset_omega cover a n k hx⟩ hx
  · intro f a n ψ x hx hn
    have h := rawG_at_branch cover f.val f.property a n (some ψ)
      ⟨x, ψ.source_shrinking hx⟩ hx hn
    change rawG cover f.val a ⟨x, ψ.source_shrinking hx⟩ =
      (T ψ.arrow x hx).symm (f.val n ⟨ψ.arrow.psi x, ψ.target_shrinking hx⟩)
    rw [h]
    dsimp only [inverseTransport, Branch.transport, Branch.psi, ambientSequence]
    rw [dif_pos (ψ.target_shrinking hx)]
  · intro f a
    exact (G cover f).property.1 a
  · intro f a γ x hx
    exact (G cover f).property.2.1 a γ x hx
  · intro f a b θ x hx
    exact (G cover f).property.2.2 a b θ x hx
  · intro f n y hy
    exact rawG_on_piece cover f.val f.property n y hy
  · intro f n y hy
    rw [normSquare_chart]
    change (‖rawG cover f.val (cover.chart n) y‖₊ ^ 2 : ℝ) = _
    rw [rawG_on_piece cover f.val f.property n y hy]
    rfl
  · intro f g
    apply Subtype.ext
    funext a x
    change rawG cover (f.val + g.val) a x = rawG cover f.val a x + rawG cover g.val a x
    dsimp only [rawG]
    rw [ambientSequence_add]
    exact map_add _ _ _
  · intro c f
    apply Subtype.ext
    funext a x
    change rawG cover (c • f.val) a x = c • rawG cover f.val a x
    dsimp only [rawG]
    rw [ambientSequence_smul]
    dsimp only [inverseTransport, Pi.smul_apply]
    exact map_smul _ _ _
  · apply Subtype.ext
    funext a x
    change rawG cover (0 : SequenceFields cover) a x = 0
    dsimp only [rawG]
    rw [ambientSequence_zero]
    exact map_zero _

end DedekindZetaZeroFree.KPContActualCotangentExactMeasurableGluing

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cotangent_exact_measurable_gluing
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (cover : KPContActualCotangentCountableShrinking.CountableCover F ζ hζ U R P H) :
    KPContActualCotangentExactMeasurableGluing.Properties cover := by
  exact KPContActualCotangentExactMeasurableGluing.properties cover

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.EquivariantHilbertSum
section








noncomputable section
open scoped NumberField BigOperators
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualCotangentPieceHilbertSum
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (a : ShrunkChart F ζ hζ U R P H)

def actualAction (γ : Gamma a) (y : a.domain) : a.domain := a.action γ.val.1 y

theorem action_continuous (γ : Gamma a) : Continuous (actualAction a γ) :=
  ((KPCuspSiegel.continuous_action F (γ.val.1.val : KPCuspArithmetic.PGL2 F)).comp
    continuous_subtype_val).subtype_mk _

def actualActionEquiv (γ : Gamma a) : a.domain ≃ᵐ a.domain where
  toFun := actualAction a γ
  invFun := actualAction a γ⁻¹
  left_inv y := by
    apply Subtype.ext
    change (γ.val.1.val : KPCuspArithmetic.PGL2 F)⁻¹ •
      ((γ.val.1.val : KPCuspArithmetic.PGL2 F) • y.val) = y.val
    exact inv_smul_smul _ _
  right_inv y := by
    apply Subtype.ext
    change (γ.val.1.val : KPCuspArithmetic.PGL2 F) •
      ((γ.val.1.val : KPCuspArithmetic.PGL2 F)⁻¹ • y.val) = y.val
    exact smul_inv_smul _ _
  measurable_toFun := (action_continuous a γ).measurable
  measurable_invFun := (action_continuous a γ⁻¹).measurable

theorem action_preserving (γ : Gamma a) :
    MeasurePreserving (actualActionEquiv a γ) a.liftedMeasure a.liftedMeasure := by
  let g : KPCuspArithmetic.PGL2 F := γ.val.1.val
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  have he : (fun x : KPCuspGenuineMonodromy.SymmetricSpace F => g • x) ⁻¹' a.domain =
      a.domain := by
    ext x
    constructor
    · intro hx
      have hh := (actualAction a γ⁻¹ ⟨g • x, hx⟩).property
      simpa [actualAction, ShrunkChart.action, g] using hh
    · intro hx
      exact (actualAction a γ ⟨x, hx⟩).property
  have hp := (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g).restrict_preimage
    a.domain_open.measurableSet
  rw [he] at hp
  have hc := measurePreserving_subtype_coe (μa := μ.restrict a.domain)
    a.domain_open.measurableSet
  rw [Measure.restrict_restrict a.domain_open.measurableSet, Set.inter_self] at hc
  have hcomp := hp.comp hc
  have hmap : Measure.map (actualActionEquiv a γ)
      (Measure.comap (Subtype.val : a.domain → _) (μ.restrict a.domain)) =
      Measure.comap (Subtype.val : a.domain → _) (μ.restrict a.domain) := by
    apply (MeasurableEmbedding.subtype_coe a.domain_open.measurableSet).map_injective
    rw [Measure.map_map measurable_subtype_coe (actualActionEquiv a γ).measurable]
    exact hcomp.map_eq.trans hc.map_eq.symm
  exact (show MeasurePreserving (actualActionEquiv a γ)
    (Measure.comap (Subtype.val : a.domain → _) (μ.restrict a.domain))
    (Measure.comap (Subtype.val : a.domain → _) (μ.restrict a.domain)) from
      ⟨(actualActionEquiv a γ).measurable, hmap⟩).smul_measure _

def coordinates (y : a.domain) : omega a :=
  ⟨labeledAInv (placeEquiv F ζ hζ) y.val, by
    change labeledA (placeEquiv F ζ hζ)
      (labeledAInv (placeEquiv F ζ hζ) y.val) ∈ a.domain
    have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
        labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
      intro z; funext k; simp [labeledA, labeledAInv]
    rw [hi]
    exact y.property⟩

theorem coordinates_continuous : Continuous (coordinates a) := by
  apply Continuous.subtype_mk
  apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
  exact (continuous_pi fun k => continuous_apply _).comp continuous_subtype_val

def actualTensor (γ : Gamma a) (y : a.domain) : E F ≃ₗᵢ[ℂ] E F :=
  T (isotropyArrow a γ) (coordinates a y).val
    (KPContActualCotangentMeasurableFamilies.omega_subset_larger a (coordinates a y).property)

theorem tensor_measurable (γ : Gamma a) :
    Measurable (fun p : a.domain × E F => actualTensor a γ p.1 p.2) := by
  have hc : Continuous (fun y : omega a => twistedOperator (isotropyArrow a γ) y.val) :=
    ((smooth_operators (isotropyArrow a γ)).2.continuousOn.mono
      (KPContActualCotangentMeasurableFamilies.omega_subset_larger a)).restrict
  exact (((hc.comp (coordinates_continuous a)).comp continuous_fst).clm_apply
    continuous_snd).measurable

private theorem same_labels {i : Fin (H.atlas U).componentCount}
    {b c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (e f : Arrow b c) (hγ : e.gamma = f.gamma) (hr : e.root = f.root)
    (x : KPContCotangentActualOverlap.M F) (he : x ∈ e.domain) (hf : x ∈ f.domain) : T e x he = T f x hf := by
  apply LinearIsometryEquiv.ext
  intro v
  change twistedOperator e x v = twistedOperator f x v
  simp only [twistedOperator, Arrow.phase, Arrow.psi, Q, hγ, hr]

theorem tensor_one (y : a.domain) :
    actualTensor a 1 y = LinearIsometryEquiv.refl ℂ (E F) := by
  unfold actualTensor
  have hx := KPContActualCotangentMeasurableFamilies.omega_subset_larger a
    (coordinates a y).property
  exact (same_labels (isotropyArrow a 1) (identity (isotropyChart a)) rfl rfl
    (coordinates a y).val hx hx).trans (T_identity _ _ hx)

theorem coordinates_action (γ : Gamma a) (y : a.domain) :
    (coordinates a (actualActionEquiv a γ y)).val =
      (isotropyArrow a γ).psi (coordinates a y).val := by
  change labeledAInv (placeEquiv F ζ hζ) (γ.val.1.val • y.val) = _
  have hi : labeledA (placeEquiv F ζ hζ) (coordinates a y).val = y.val := by
    funext k; simp [coordinates, labeledA, labeledAInv]
  change labeledAInv (placeEquiv F ζ hζ) (γ.val.1.val • y.val) =
    labeledAInv (placeEquiv F ζ hζ)
      ((1⁻¹ * γ.val.1.val * 1) • labeledA (placeEquiv F ζ hζ) (coordinates a y).val)
  rw [hi]
  simp

theorem tensor_mul (γ δ : Gamma a) (y : a.domain) (v : E F) :
    actualTensor a (γ * δ) y v =
      actualTensor a γ (actualActionEquiv a δ y) (actualTensor a δ y v) := by
  have hx := KPContActualCotangentMeasurableFamilies.omega_subset_larger a
    (coordinates a y).property
  have ht := KPContActualCotangentMeasurableFamilies.omega_subset_larger a
    (coordinates a (actualActionEquiv a δ y)).property
  rw [coordinates_action a δ y] at ht
  have hc := T_comp (isotropyArrow a γ) (isotropyArrow a δ)
    (coordinates a y).val hx ht
  have hs := same_labels (isotropyArrow a (γ * δ))
    (comp (isotropyArrow a γ) (isotropyArrow a δ)) rfl rfl
    (coordinates a y).val hx ⟨hx, ht⟩
  unfold actualTensor
  rw [hs, hc]
  simp only [LinearIsometryEquiv.trans_apply]
  change twistedOperator (isotropyArrow a γ) ((isotropyArrow a δ).psi (coordinates a y).val)
    (twistedOperator (isotropyArrow a δ) (coordinates a y).val v) =
    twistedOperator (isotropyArrow a γ) (coordinates a (actualActionEquiv a δ y)).val
      (twistedOperator (isotropyArrow a δ) (coordinates a y).val v)
  rw [coordinates_action a δ y]

instance gammaFintype : Fintype (Gamma a) := by
  letI := finite_Gamma a
  exact Fintype.ofFinite _

def localData : KPMeasurableLocalL2.Data a.domain (E F) (Gamma a) where
  measure := a.liftedMeasure
  action := actualActionEquiv a
  action_one y := by
    apply Subtype.ext
    change (1 : KPCuspArithmetic.PGL2 F) • y.val = y.val
    exact one_smul _ _
  action_mul γ δ y := by
    apply Subtype.ext
    change (γ.val.1.val * δ.val.1.val : KPCuspArithmetic.PGL2 F) • y.val =
      γ.val.1.val • (δ.val.1.val • y.val)
    exact mul_smul _ _ _
  invariant_measure := action_preserving a
  tensor := actualTensor a
  measurable_tensor := tensor_measurable a
  tensor_one := tensor_one a
  tensor_mul := tensor_mul a

variable (cover : CountableCover F ζ hζ U R P H)

def supportedPiece (n : ℕ) : KPMeasurableLocalL2.Piece (localData (cover.chart n)) where
  set := KPContActualCotangentBorelRefinement.liftedPiece cover n
  measurableSet := (kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover).lifted_measurable n
  invariant γ y := by
    let hp := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
    constructor
    · intro hy
      have hinv := hp.lifted_invariant n γ⁻¹.val.1
      have hm := Set.mem_image_of_mem ((cover.chart n).action γ⁻¹.val.1) hy
      rw [hinv] at hm
      have he : (cover.chart n).action γ⁻¹.val.1
          ((cover.chart n).action γ.val.1 y) = y :=
        (actualActionEquiv (cover.chart n) γ).left_inv y
      change (cover.chart n).action γ⁻¹.val.1
        ((cover.chart n).action γ.val.1 y) ∈ _ at hm
      simpa only [he] using hm
    · intro hy
      have hm := Set.mem_image_of_mem ((cover.chart n).action γ.val.1) hy
      rw [hp.lifted_invariant n γ.val.1] at hm
      exact hm

def Q (n : ℕ) : Submodule ℂ (Lp (E F) 2 (cover.chart n).liftedMeasure) :=
  KPMeasurableLocalL2.Q (localData (cover.chart n)) (supportedPiece cover n)

instance qInnerProductSpace (n : ℕ) : InnerProductSpace ℂ (Q cover n) :=
  KPMeasurableLocalL2.Q_innerProductSpace (localData (cover.chart n)) (supportedPiece cover n)

instance qCompleteSpace (n : ℕ) : CompleteSpace (Q cover n) :=
  KPMeasurableLocalL2.Q_completeSpace (localData (cover.chart n)) (supportedPiece cover n)

abbrev PieceHilbert := lp (fun n : ℕ => ↥(Q cover n)) 2

instance pieceHilbertNormedAddCommGroup : NormedAddCommGroup (PieceHilbert cover) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun n : ℕ => ↥(Q cover n)) 2))

instance pieceHilbertNormedSpace : NormedSpace ℂ (PieceHilbert cover) :=
  inferInstanceAs (NormedSpace ℂ (lp (fun n : ℕ => ↥(Q cover n)) 2))

instance pieceHilbertInnerProductSpace : InnerProductSpace ℂ (PieceHilbert cover) :=
  inferInstanceAs (InnerProductSpace ℂ (lp (fun n : ℕ => ↥(Q cover n)) 2))

instance pieceHilbertCompleteSpace : CompleteSpace (PieceHilbert cover) :=
  inferInstanceAs (CompleteSpace (lp (fun n : ℕ => ↥(Q cover n)) 2))

theorem inner_eq_tsum (u w : PieceHilbert cover) :
    inner ℂ u w = ∑' n, inner ℂ (u n) (w n) :=
  lp.inner_eq_tsum u w

theorem norm_sq_eq_tsum (u : PieceHilbert cover) :
    ‖u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (E := fun n : ℕ => ↥(Q cover n))
    (p := 2) (by norm_num) u

end DedekindZetaZeroFree.KPContActualCotangentPieceHilbertSum

namespace DedekindZetaZeroFree

open KPContActualCotangentPieceHilbertSum

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.GluedSquareIntegrals
section







noncomputable section
open scoped Classical NumberField ENNReal BigOperators
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentGluedPieceIntegral

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualCotangentCountableShrinking KPContActualCotangentBorelRefinement
open KPContActualCotangentExactMeasurableGluing
open KPContActualCotangentPieceHilbertSum
open KPContActualCotangentMeasurableFamilies
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def pieceCoefficient (cover : CountableCover F ζ hζ U R P H)
    (f : PieceSequence cover) (n : ℕ) (y : (cover.chart n).domain) : E F :=
  f.val n (coordinates (cover.chart n) y)

def pieceSquareIntegral (cover : CountableCover F ζ hζ U R P H)
    (f : PieceSequence cover) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ y in liftedPiece cover n, ENNReal.ofReal (‖pieceCoefficient cover f n y‖ ^ 2)
    ∂(cover.chart n).liftedMeasure

def RepresentsComponents (cover : CountableCover F ζ hζ U R P H)
    (f : PieceSequence cover) (u : PieceHilbert cover) : Prop :=
  ∀ n : ℕ, pieceCoefficient cover f n =ᵐ[(cover.chart n).liftedMeasure]
    ((u n).val : (cover.chart n).domain → E F)

structure Properties (cover : CountableCover F ζ hζ U R P H) : Prop where
  integral_eq_tsum : ∀ f : PieceSequence cover,
    (∫⁻ x, ENNReal.ofReal ((normSquare (G cover f) x : ℝ))
      ∂(baseMeasure (R := R) (P := P) (U := U))) =
        ∑' n, pieceSquareIntegral cover f n
  component_integral_eq : ∀ (f : PieceSequence cover) (u : PieceHilbert cover),
    RepresentsComponents cover f u → ∀ n : ℕ,
      pieceSquareIntegral cover f n = ENNReal.ofReal (‖u n‖ ^ 2)
  tsum_eq_norm_sq : ∀ (f : PieceSequence cover) (u : PieceHilbert cover),
    RepresentsComponents cover f u →
      (∑' n, pieceSquareIntegral cover f n) = ENNReal.ofReal (‖u‖ ^ 2)
  tsum_lt_top : ∀ (f : PieceSequence cover) (u : PieceHilbert cover),
    RepresentsComponents cover f u → (∑' n, pieceSquareIntegral cover f n) < ⊤
  gluing_squareFinite : ∀ (f : PieceSequence cover) (u : PieceHilbert cover),
    RepresentsComponents cover f u → squareFinite (G cover f)

private lemma labeledA_labeledAInv_local
    (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA p (labeledAInv p x) = x := by
  funext k
  simp [labeledA, labeledAInv]

private lemma toBase_eq_q (cover : CountableCover F ζ hζ U R P H) (n : ℕ)
    (y : (cover.chart n).domain) :
    (cover.chart n).toBase y
      = KPContCotangentOverlapRationalBranches.q (cover.chart n)
          (coordinates (cover.chart n) y).val := by
  have key : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z :=
    fun z => labeledA_labeledAInv_local _ z
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q, coordinates]
  rw [key]

private lemma lintegral_ofReal_norm_sq_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : Lp (E F) 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ∂μ = ENNReal.ofReal (‖w‖ ^ 2) := by
  have hpoint : ∀ x, ENNReal.ofReal (‖w x‖ ^ 2) = (‖w x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    intro x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]
  have hfin : (∫⁻ x, (‖w x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ) < ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (μ := μ) (p := 2)
      (f := (w : X → E F)) (by norm_num) (by norm_num) (Lp.eLpNorm_lt_top w)
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
    simpa only [enorm_eq_nnnorm] using h
  have h1 : ‖w‖ ^ 2 = (∫⁻ x, (‖w x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ).toReal := by
    have h0 : ‖w‖ ^ 2 = RCLike.re (inner ℂ w w) := norm_sq_eq_re_inner w
    rw [L2.inner_def, L2.integral_inner_eq_sq_eLpNorm, RCLike.ofReal_re] at h0
    simpa using h0
  calc ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ∂μ
      = ∫⁻ x, (‖w x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ := lintegral_congr hpoint
    _ = ENNReal.ofReal (‖w‖ ^ 2) := by
        rw [h1, ENNReal.ofReal_toReal hfin.ne]

private lemma glued_integral_eq_tsum
    (cover : CountableCover F ζ hζ U R P H)
    (hb : KPContActualCotangentBorelRefinement.Properties cover)
    (hg : KPContActualCotangentExactMeasurableGluing.Properties cover)
    (f : PieceSequence cover) :
    (∫⁻ x, ENNReal.ofReal ((normSquare (G cover f) x : ℝ))
        ∂(baseMeasure (R := R) (P := P) (U := U))) =
      ∑' n, pieceSquareIntegral cover f n := by
  have hmeas : Measurable (fun x => (normSquare (G cover f) x : ℝ≥0∞)) :=
    (measurable_normSquare (G cover f)).coe_nnreal_ennreal
  have hstep : ∀ n, (∫⁻ y in liftedPiece cover n,
      (normSquare (G cover f) ((cover.chart n).toBase y) : ℝ≥0∞)
        ∂(cover.chart n).liftedMeasure) = pieceSquareIntegral cover f n := by
    intro n
    rw [pieceSquareIntegral]
    refine setLIntegral_congr_fun (hb.lifted_measurable n) ?_
    intro y hy
    have hmem : KPContCotangentOverlapRationalBranches.q (cover.chart n)
        (coordinates (cover.chart n) y).val ∈ basePiece cover n := by
      rw [← toBase_eq_q cover n y]; exact hy
    have hsq := hg.normSquare_on_piece f n (coordinates (cover.chart n) y) hmem
    change (normSquare (G cover f) ((cover.chart n).toBase y) : ℝ≥0∞) =
      ENNReal.ofReal (‖pieceCoefficient cover f n y‖ ^ 2)
    rw [toBase_eq_q cover n y, ← ENNReal.ofReal_coe_nnreal, hsq]
    rfl
  calc ∫⁻ x, ENNReal.ofReal ((normSquare (G cover f) x : ℝ))
        ∂(baseMeasure (R := R) (P := P) (U := U))
      = ∫⁻ x, (normSquare (G cover f) x : ℝ≥0∞)
        ∂(baseMeasure (R := R) (P := P) (U := U)) :=
        lintegral_congr fun x => ENNReal.ofReal_coe_nnreal
    _ = ∑' n, ∫⁻ y in liftedPiece cover n,
          (normSquare (G cover f) ((cover.chart n).toBase y) : ℝ≥0∞)
            ∂(cover.chart n).liftedMeasure := hb.lintegral_eq_tsum _ hmeas
    _ = ∑' n, pieceSquareIntegral cover f n := tsum_congr hstep

private lemma glued_piece_eq
    (cover : CountableCover F ζ hζ U R P H)
    (hb : KPContActualCotangentBorelRefinement.Properties cover)
    (hg : KPContActualCotangentExactMeasurableGluing.Properties cover)
    (f : PieceSequence cover) (u : PieceHilbert cover)
    (hf : RepresentsComponents cover f u) (n : ℕ) :
    pieceSquareIntegral cover f n = ENNReal.ofReal (‖u n‖ ^ 2) := by
  have hA : pieceSquareIntegral cover f n
      = ∫⁻ y in liftedPiece cover n,
          ENNReal.ofReal (‖((u n).val : (cover.chart n).domain → E F) y‖ ^ 2)
            ∂(cover.chart n).liftedMeasure := by
    rw [pieceSquareIntegral]
    refine setLIntegral_congr_fun_ae (hb.lifted_measurable n) ?_
    filter_upwards [hf n] with y hy
    intro _
    rw [hy]
  have hsupp : ∀ᵐ y ∂(cover.chart n).liftedMeasure, y ∉ liftedPiece cover n →
      ((u n).val : (cover.chart n).domain → E F) y = 0 :=
    ((KPMeasurableLocalL2.mem_Q_iff (localData (cover.chart n)) (supportedPiece cover n)
      ((u n).val)).mp (u n).property).2
  have hB : (∫⁻ y in liftedPiece cover n,
        ENNReal.ofReal (‖((u n).val : (cover.chart n).domain → E F) y‖ ^ 2)
          ∂(cover.chart n).liftedMeasure)
      = ∫⁻ y, ENNReal.ofReal (‖((u n).val : (cover.chart n).domain → E F) y‖ ^ 2)
          ∂(cover.chart n).liftedMeasure := by
    rw [← lintegral_indicator (hb.lifted_measurable n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hsupp] with y hy
    by_cases hyy : y ∈ liftedPiece cover n
    · rw [Set.indicator_of_mem hyy]
    · rw [Set.indicator_of_notMem hyy, hy hyy]; simp
  have hC : (∫⁻ y, ENNReal.ofReal (‖((u n).val : (cover.chart n).domain → E F) y‖ ^ 2)
          ∂(cover.chart n).liftedMeasure) = ENNReal.ofReal (‖u n‖ ^ 2) := by
    have h := lintegral_ofReal_norm_sq_eq ((cover.chart n).liftedMeasure) ((u n).val)
    simpa using h
  exact hA.trans (hB.trans hC)

private lemma glued_tsum_eq
    (cover : CountableCover F ζ hζ U R P H)
    (hb : KPContActualCotangentBorelRefinement.Properties cover)
    (hg : KPContActualCotangentExactMeasurableGluing.Properties cover)
    (f : PieceSequence cover) (u : PieceHilbert cover)
    (hf : RepresentsComponents cover f u) :
    (∑' n, pieceSquareIntegral cover f n) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hsumm : Summable (fun n => ‖u n‖ ^ 2) := by
    simpa using (memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
      (lp.memℓp u)
  have hcongr : (∑' n, pieceSquareIntegral cover f n) =
      ∑' n, ENNReal.ofReal (‖u n‖ ^ 2) :=
    tsum_congr fun n => glued_piece_eq cover hb hg f u hf n
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsumm,
    ← norm_sq_eq_tsum cover u]

private lemma glued_tsum_lt_top
    (cover : CountableCover F ζ hζ U R P H)
    (hb : KPContActualCotangentBorelRefinement.Properties cover)
    (hg : KPContActualCotangentExactMeasurableGluing.Properties cover)
    (f : PieceSequence cover) (u : PieceHilbert cover)
    (hf : RepresentsComponents cover f u) :
    (∑' n, pieceSquareIntegral cover f n) < ⊤ := by
  rw [glued_tsum_eq cover hb hg f u hf]
  exact ENNReal.ofReal_lt_top

end DedekindZetaZeroFree.KPContActualCotangentGluedPieceIntegral

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cotangent_glued_piece_integral
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (cover : KPContActualCotangentCountableShrinking.CountableCover F ζ hζ U R P H) :
    KPContActualCotangentGluedPieceIntegral.Properties cover := by
  classical
  have hb := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H cover
  have hg := kp_cont_actual_cotangent_exact_measurable_gluing F ζ hζ μG hμG U R hR P H cover
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact KPContActualCotangentGluedPieceIntegral.glued_integral_eq_tsum cover hb hg
  · intro f u hf n
    exact KPContActualCotangentGluedPieceIntegral.glued_piece_eq cover hb hg f u hf n
  · intro f u hf
    exact KPContActualCotangentGluedPieceIntegral.glued_tsum_eq cover hb hg f u hf
  · intro f u hf
    exact KPContActualCotangentGluedPieceIntegral.glued_tsum_lt_top cover hb hg f u hf
  · intro f u hf
    unfold KPContActualCotangentMeasurableFamilies.squareFinite
    rw [KPContActualCotangentGluedPieceIntegral.glued_integral_eq_tsum cover hb hg f]
    exact KPContActualCotangentGluedPieceIntegral.glued_tsum_lt_top cover hb hg f u hf

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cotangent.PlaceProjection
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContActualCotangentPlaceProjection

open KPContActualCotangentMeasurableFamilies
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

section BlockCalculus

open scoped ContDiff
open Topology
open KPContCotangentRealOrthogonalComplexification

private theorem action_diff (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ContDiff ℝ ∞ (KPArch.action g) := by
  have h := (KPArch.productAction_contDiff 1 (fun _ => g)).of_le
    (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)
  exact (contDiff_apply ℝ (fun _ => KPArch.H3) (0 : Fin 1)).comp
    (h.comp (show ContDiff ℝ ∞ (fun z : KPArch.H3 => (fun _ : Fin 1 => z)) by fun_prop))
private theorem product_deriv (n : ℕ) (g : Fin n → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z v : KPArch.Space n) (i : Fin n) (hv : v i = 0) :
    (fderiv ℝ (KPArch.productAction n g) z v) i = 0 := by
  have ha (i : Fin n) : DifferentiableAt ℝ (KPArch.action (g i)) (z i) :=
    (action_diff (g i)).differentiable (by simp) (z i)
  have hp : fderiv ℝ (KPArch.productAction n g) z =
      ContinuousLinearMap.pi (fun i =>
        (fderiv ℝ (KPArch.action (g i)) (z i)).comp (ContinuousLinearMap.proj i)) := by
    unfold KPArch.productAction
    change fderiv ℝ (fun z : KPArch.Space n => fun i => (KPArch.action (g i) ∘ (fun z : KPArch.Space n => z i)) z) z = _
    rw [fderiv_pi (fun i => (ha i).comp z (differentiableAt_apply i z))]
    congr 1
    funext i
    rw [fderiv_comp z (ha i) (differentiableAt_apply i z)]
    congr 1
    exact (ContinuousLinearMap.proj i : KPArch.Space n →L[ℝ] KPArch.H3).hasFDerivAt.fderiv
  rw [hp]
  simp [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, hv]
private theorem coframe_zero (n : ℕ) (p v : HyperbolicChart.Space n) (i : Fin n)
    (hv : ∀ k, v (i,k) = 0) : ∀ k, CotangentLogCoframe.C n p v (i,k) = 0 := by
  intro k
  fin_cases k <;> simp [CotangentLogCoframe.C, hv]
private theorem A_zero (n : ℕ) (v : HyperbolicChart.Space n) (i : Fin n)
    (hv : ∀ k, v (i,k) = 0) : CotangentLogCoframe.A n v i = 0 := by
  simp [CotangentLogCoframe.A_apply, hv]
private theorem Ainv_zero (n : ℕ) (v : KPArch.Space n) (i : Fin n)
    (hv : v i = 0) : ∀ k, (CotangentLogCoframe.A n).symm v (i,k) = 0 := by
  intro k
  fin_cases k <;> simp [CotangentLogCoframe.A, hv]
private theorem H_basis_zero (n : ℕ) (p : HyperbolicChart.Space n) (i j : Fin n)
    (hij : i ≠ j) (l : Fin 3) : ∀ k,
      CotangentLogCoframe.H n p (EuclideanSpace.basisFun (Fin n × Fin 3) ℝ (j,l)) (i,k) = 0 := by
  intro k
  have hne : ∀ k : Fin 3, (i,k) ≠ (j,l) := fun k h => hij (congrArg Prod.fst h)
  fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C, EuclideanSpace.basisFun_apply, hne, hij]

private theorem formula_deriv_zero (n : ℕ) (g : Fin n → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (p v : HyperbolicChart.Space n) (i : Fin n) (hv : ∀ k, v (i,k) = 0) : ∀ k,
    fderiv ℝ (fun x => (CotangentLogCoframe.A n).symm
      (KPArch.productAction n g (CotangentLogCoframe.A n x))) p v (i,k) = 0 := by
  have hd := (CotangentLogCoframe.A n).symm.hasFDerivAt.comp p
    (((KPArch.productAction_contDiff n g).differentiable (by simp)
      (CotangentLogCoframe.A n p)).hasFDerivAt.comp p (CotangentLogCoframe.A n).hasFDerivAt)
  change HasFDerivAt (fun x => (CotangentLogCoframe.A n).symm
    (KPArch.productAction n g (CotangentLogCoframe.A n x))) _ p at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  apply Ainv_zero
  apply product_deriv
  exact A_zero n v i hv

private theorem Q_block {c : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F:=F) (ζ:=ζ) (hζ:=hζ) (U:=U) (H:=H) c}
    (e : Arrow a b) (hab : b.places = a.places) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (i j : Fin (d F)) (hij : i ≠ j) (k l : Fin 3) :
    Q e x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℝ (j,l)) (i,k) = 0 := by
  obtain ⟨g, -, hg⟩ := actual_local_formula e
  have heq : e.psi =ᶠ[𝓝 x] (fun y => (CotangentLogCoframe.A (d F)).symm
      (KPArch.productAction (d F) g (CotangentLogCoframe.A (d F) y))) := by
    filter_upwards [e.isOpen_domain.mem_nhds hx] with y hy
    have hh := hg hy
    rw [hab, Equiv.self_trans_symm] at hh
    exact hh
  unfold Q
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  apply coframe_zero
  rw [heq.fderiv_eq]
  apply formula_deriv_zero
  exact H_basis_zero (d F) x i j hij l

 def mask (i : Fin (d F)) (v : E F) : E F :=
  WithLp.toLp 2 (fun jk => if jk.1 = i then v jk else 0)
 theorem T_mask {c : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F:=F) (ζ:=ζ) (hζ:=hζ) (U:=U) (H:=H) c}
    (e : Arrow a b) (hab : b.places = a.places) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (i : Fin (d F)) (v : E F) : T e x hx (mask i v) = mask i (T e x hx v) := by
  ext jk
  obtain ⟨j,k⟩ := jk
  change (e.phase x • operatorComplexification _ (Q e x) (mask i v)) (j,k) = _
  change e.phase x * (operatorComplexification _ (Q e x) (mask i v)) (j,k) =
    if j = i then e.phase x * (operatorComplexification _ (Q e x) v) (j,k) else 0
  rw [operatorComplexification_apply, operatorComplexification_apply]
  by_cases hji : j = i
  · simp only [hji, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro lk hlk
    obtain ⟨l,m⟩ := lk
    by_cases hli : l = i
    · simp [mask, hli]
    · rw [Q_block e hab x hx i l (Ne.symm hli) k m]
      simp
  · simp only [hji, ite_false]
    have hz : ∀ lm : Fin (d F) × Fin 3,
        (↑((Q e x (EuclideanSpace.basisFun (Fin (d F) × Fin 3) ℝ lm)) (j,k)) : ℂ) * mask i v lm = 0 := by
      rintro ⟨l,m⟩
      by_cases hli : l = i
      · rw [Q_block e hab x hx j l (by simpa [hli] using hji) k m]
        simp
      · simp [mask, hli]
    rw [Finset.sum_eq_zero (fun lm _ => hz lm), mul_zero]
private theorem cast_places {i j : Fin (H.atlas U).componentCount} (h : i = j)
    (s : LiftedChart (F:=F) (ζ:=ζ) (hζ:=hζ) (U:=U) (H:=H) i) :
    (h ▸ s).places = s.places := by
  cases h
  rfl
 theorem target_places (a b : ShrunkChart F ζ hζ U R P H) (h : a.component = b.component) :
    (targetChart a b h).places = (isotropyChart a).places := by
  unfold targetChart
  rw [cast_places]
  rfl

end BlockCalculus

def project (i : Fin (d F)) :
    Family (U := U) (H := H) →ₗ[ℂ] Family (U := U) (H := H) where
  toFun W := ⟨fun a x => WithLp.toLp 2
    (fun jk => if jk.1 = i then coefficient W a x jk else 0), by
      refine ⟨?_, ?_, ?_⟩
      · intro a
        apply (WithLp.measurable_toLp 2 _).comp
        apply measurable_pi_lambda
        intro jk
        by_cases hji : jk.1 = i
        · simp only [hji, ite_true]
          exact ((EuclideanSpace.proj jk : E F →L[ℂ] ℂ).continuous.measurable).comp
            (W.property.1 a)
        · simp only [hji, ite_false]
          exact measurable_const
      · intro a γ x hx
        change mask i _ = T (isotropyArrow a γ) x (omega_subset_larger a hx) (mask i _)
        exact (congrArg (mask i) (W.property.2.1 a γ x hx)).trans
          (T_mask (isotropyArrow a γ) rfl x (omega_subset_larger a hx) i _).symm
      · intro a b e x hx
        change mask i _ = T e.arrow x hx (mask i _)
        exact (congrArg (mask i) (W.property.2.2 a b e x hx)).trans
          (T_mask e.arrow (target_places a b e.component_eq) x hx i _).symm⟩
  map_add' := by
    intro V W
    apply Subtype.ext
    funext a x
    ext jk
    simp only [coefficient]
    by_cases h : jk.1 = i <;> simp [h]
  map_smul' := by
    intro c W
    apply Subtype.ext
    funext a x
    ext jk
    simp only [coefficient]
    by_cases h : jk.1 = i <;> simp [h]

theorem coefficient_project (i : Fin (d F)) (W : Family (U := U) (H := H))
    (a : Chart (U := U) (H := H)) (x : omega a) (j : Fin (d F)) (k : Fin 3) :
    coefficient (project i W) a x (j, k) =
      if j = i then coefficient W a x (j, k) else 0 := by
  rfl

end DedekindZetaZeroFree.KPContActualCotangentPlaceProjection

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.NormSheetLogarithmicOperators
section







namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

def localUnitsRaw (A : SArithmeticData F) : A.G ≃* (SLocalProduct F A.Sf)ˣ :=
  ((MulEquiv.piUnits).symm.prodCongr (MulEquiv.piUnits).symm).trans
    (MulEquiv.prodUnits).symm

def ellRaw (A : SArithmeticData F) (T : ℝ) : (SLocalProduct F A.Sf)ˣ :=
  if hT : 0 < T then localUnitsRaw A (A.radialSection T hT) else 1

def sheetPointRaw (A : SArithmeticData F) (T : ℝ) (t : A.G1) :
    (SLocalProduct F A.Sf)ˣ := localUnitsRaw A t.val * ellRaw A T

def complexNormFlowRaw (A : SArithmeticData F) (w : InfinitePlace F)
    (u : ℝ) (x : SLocalProduct F A.Sf) : SLocalProduct F A.Sf :=
  (Function.update x.1 w
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
      (Real.exp (u / 2) : ℂ) * x.1 w), x.2)

def logDerivativeRaw (A : SArithmeticData F) (w : InfinitePlace F) (k : ℕ)
    (f : SLocalProduct F A.Sf → ℂ) (x : SLocalProduct F A.Sf) : ℂ :=
  iteratedDeriv k (fun u : ℝ => f (complexNormFlowRaw A w u x)) 0

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.TensorLogarithmicDerivativeEnvelopes
section







namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

namespace FourierEnvelopePrivate

def complexEuler (g : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  (1 / 2 : ℝ) • SchwartzMap.bilinLeftCLM
    (ContinuousLinearMap.apply (E' := ℂ) ℝ ℂ).flip
    (Function.HasTemperateGrowth.id') (SchwartzMap.fderivCLM ℝ ℂ ℂ g)

@[simp] theorem complexEuler_apply (g : SchwartzMap ℂ ℂ) (z : ℂ) :
    complexEuler g z = (1 / 2 : ℝ) • fderiv ℝ g z z := rfl

theorem hasDerivAt_complexNormFlow (g : SchwartzMap ℂ ℂ) (z : ℂ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => g ((Real.exp (v / 2) : ℂ) * z))
      (complexEuler g ((Real.exp (u / 2) : ℂ) * z)) u := by
  have h : HasDerivAt (fun v : ℝ => Real.exp (v / 2))
      (Real.exp (u / 2) / 2) u :=
    by simpa [div_eq_mul_inv] using ((hasDerivAt_id u).div_const 2).exp
  have hc := h.ofReal_comp.mul_const z
  have hd := g.differentiableAt.hasFDerivAt.comp_hasDerivAt u hc
  convert hd using 1
  · rfl
  · rw [complexEuler_apply, ← map_smul]
    congr 1
    simp [smul_eq_mul]
    ring

theorem iteratedDeriv_complexNormFlow (g : SchwartzMap ℂ ℂ) (k : ℕ) (z : ℂ) (u : ℝ) :
    iteratedDeriv k (fun v : ℝ => g ((Real.exp (v / 2) : ℂ) * z)) u =
      ((complexEuler^[k]) g) ((Real.exp (u / 2) : ℂ) * z) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hf : iteratedDeriv k (fun v : ℝ => g ((Real.exp (v / 2) : ℂ) * z)) =
        fun v : ℝ => ((complexEuler^[k]) g) ((Real.exp (v / 2) : ℂ) * z) := funext ih
    rw [hf, (hasDerivAt_complexNormFlow ((complexEuler^[k]) g) z u).deriv,
      Function.iterate_succ_apply']

set_option backward.isDefEq.respectTransparency false in
private theorem mixed_flow_complex (A : SArithmeticData F) (w : InfinitePlace F)
    (u : ℝ) (x : SLocalProduct F A.Sf) (v : {v : InfinitePlace F // v.IsComplex}) :
    (InfiniteAdeleRing.ringEquiv_mixedSpace F (complexNormFlowRaw A w u x).1).2 v =
      if v.val = w then (Real.exp (u / 2) : ℂ) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v
      else (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v := by
  change InfinitePlace.Completion.extensionEmbedding v.val
      (Function.update x.1 w
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
          (Real.exp (u / 2) : ℂ) * x.1 w) v.val) = _
  by_cases hv : v.val = w
  · subst w
    simp only [Function.update_self, ↓reduceIte]
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v.val))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v.val)).symm
        (Real.exp (u / 2) : ℂ) * x.1 v.val) = _
    rw [map_mul, RingEquiv.apply_symm_apply]
    rfl
  · rw [Function.update_of_ne hv, if_neg hv]
    rfl

private theorem real_places_empty (A : SArithmeticData F) :
    IsEmpty {v : InfinitePlace F // v.IsReal} :=
  ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place v.val)) v.property⟩

private theorem tensor_flow_factor (A : SArithmeticData F) (w : InfinitePlace F)
    (g : (v : {v : InfinitePlace F // v.IsComplex}) → SchwartzMap ℂ ℂ)
    (u : ℝ) (x : SLocalProduct F A.Sf) :
    (∏ v, g v ((InfiniteAdeleRing.ringEquiv_mixedSpace F (complexNormFlowRaw A w u x).1).2 v)) =
      g ⟨w, A.complex_place w⟩ ((Real.exp (u / 2) : ℂ) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 ⟨w, A.complex_place w⟩) *
      ∏ v ∈ Finset.univ.erase ⟨w, A.complex_place w⟩,
        g v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨w, A.complex_place w⟩)]
  congr 1
  · rw [mixed_flow_complex]; simp
  · apply Finset.prod_congr rfl
    intro v hv
    have hne : v.val ≠ w := by
      intro h
      exact (Finset.mem_erase.mp hv).1 (Subtype.ext h)
    rw [mixed_flow_complex, if_neg hne]

 theorem logDerivative_isSchwartzTensor (A : SArithmeticData F) (w : InfinitePlace F)
    (k : ℕ) (f : SLocalProduct F A.Sf → ℂ)
    (hf : ProbeSheetVerticalDecay.IsSchwartzTensor F A.Sf f) :
    ProbeSheetVerticalDecay.IsSchwartzTensor F A.Sf (logDerivativeRaw A w k f) := by
  obtain ⟨c, gr, gc, gf, hgf, hf⟩ := hf
  letI := real_places_empty A
  let v₀ : {v : InfinitePlace F // v.IsComplex} := ⟨w, A.complex_place w⟩
  let gc' := Function.update gc v₀ ((complexEuler^[k]) (gc v₀))
  refine ⟨c, gr, gc', gf, hgf, ?_⟩
  intro x
  have hflow : (fun u => f (complexNormFlowRaw A w u x)) =
      fun u => c * (gc v₀ ((Real.exp (u / 2) : ℂ) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v₀) *
        ∏ v ∈ Finset.univ.erase v₀,
          gc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
        ∏ v : ↥A.Sf, gf v (x.2 v) := by
    funext u
    rw [hf, tensor_flow_factor]
    simp [complexNormFlowRaw, v₀, mul_assoc]
  unfold logDerivativeRaw
  rw [hflow]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field,
    iteratedDeriv_complexNormFlow, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have hp : (∏ v, gc' v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) =
      ((complexEuler^[k]) (gc v₀)) ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v₀) *
      ∏ v ∈ Finset.univ.erase v₀, gc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
    simp only [gc', Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
  rw [hp]
  ring

private theorem schwartz_envelope (g : SchwartzMap ℂ ℂ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖g z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ (-(N : ℝ)) := by
  let C := (2 : ℝ) ^ N *
    (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ (2*N) 0 g)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro z
  have hpos : 0 < (1 + ‖z‖ ^ 2) ^ N := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  by_cases hz : ‖z‖ ≤ 1
  · have hp : (1 + ‖z‖ ^ 2) ^ N ≤ (2 : ℝ) ^ N := by
      apply pow_le_pow_left₀ (by positivity)
      have : ‖z‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      norm_num only [one_pow] at this
      linarith
    calc
      ‖g z‖ * (1 + ‖z‖ ^ 2) ^ N ≤
          SchwartzMap.seminorm ℂ 0 0 g * (2 : ℝ) ^ N :=
        mul_le_mul (g.norm_le_seminorm ℂ z) hp (by positivity) (apply_nonneg _ _)
      _ ≤ C := by dsimp [C]; nlinarith [apply_nonneg (SchwartzMap.seminorm ℂ (2*N) 0) g,
        (show (0 : ℝ) ≤ 2 ^ N by positivity)]
  · have hr : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, lt_of_not_ge hz]
    have hp : (1 + ‖z‖ ^ 2) ^ N ≤ (2 * ‖z‖ ^ 2) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    have hb := g.norm_pow_mul_le_seminorm ℂ (2*N) z
    calc
      ‖g z‖ * (1 + ‖z‖ ^ 2) ^ N ≤ ‖g z‖ * (2 * ‖z‖ ^ 2) ^ N :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (2 : ℝ) ^ N * (‖z‖ ^ (2*N) * ‖g z‖) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (2 : ℝ) ^ N * SchwartzMap.seminorm ℂ (2*N) 0 g :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ C := by dsimp [C]; nlinarith [apply_nonneg (SchwartzMap.seminorm ℂ 0 0) g,
        (show (0 : ℝ) ≤ 2 ^ N by positivity)]

private theorem finite_bound {E : Type} [NormedAddCommGroup E]
    (g : E → ℂ) (hg : IsLocallyConstant g) (hc : HasCompactSupport g) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ (∀ z, ‖g z‖ ≤ B) ∧
      (∀ z, R < ‖z‖ → g z = 0) := by
  obtain ⟨b, hb⟩ := (hc.isCompact_range hg.continuous).exists_bound_of_continuousOn
    continuous_id.continuousOn
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E)
  refine ⟨max b 0, max r 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro z
    exact (hb (g z) (Set.mem_range_self z)).trans (le_max_left _ _)
  · intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hh := hr hs
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact (not_lt_of_ge (hh.trans (le_max_left _ _))) hz

end FourierEnvelopePrivate

def radialFiniteEnvelopeRaw (A : SArithmeticData F) (N : ℕ) (R : ℝ)
    (x : SLocalProduct F A.Sf) : ℝ :=
  (∏ v : InfinitePlace F, (1 + ‖x.1 v‖ ^ (2 : ℕ)) ^ (-(N : ℝ))) *
    (if ∀ v : ↥A.Sf, ‖x.2 v‖ ≤ R then 1 else 0)

set_option maxHeartbeats 1000000 in

theorem raw_fourier_log_derivative_envelope
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (w : InfinitePlace F) (k N : ℕ)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ x : SLocalProduct F A.Sf,
      ‖logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0) x‖ ≤
        M * radialFiniteEnvelopeRaw A N R x := by
  classical
  have hf := FourierEnvelopePrivate.logDerivative_isSchwartzTensor A w k
    (ProbeWeight.fourier F A.Sf e μ W0)
    (ProbeSheetVerticalDecay.fourier_isSchwartzTensor A.Sf e he hne μ hμ W0 hW0 hcompact)
  obtain ⟨c, gr, gc, gf, hgf, hf⟩ := hf
  letI : IsEmpty {v : InfinitePlace F // v.IsReal} :=
    ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place v.val)) v.property⟩
  choose C hC hgc using fun v => FourierEnvelopePrivate.schwartz_envelope (gc v) N
  choose B R hB hR hgb hgzero using fun v =>
    FourierEnvelopePrivate.finite_bound (gf v) (hgf v).1 (hgf v).2
  let R₀ : ℝ := 1 + ∑ v, R v
  have hsR : 0 ≤ ∑ v : ↥A.Sf, R v := Finset.sum_nonneg (fun i _ => hR i)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; linarith
  have hRR (v : ↥A.Sf) : R v ≤ R₀ := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := R)
      (fun i _ => hR i) (Finset.mem_univ v)
    dsimp only [R₀]
    linarith
  let M : ℝ := ‖c‖ * (∏ v, C v) * ∏ v, B v
  have hpc : 0 ≤ ∏ v, C v := Finset.prod_nonneg (fun v _ => hC v)
  have hpb : 0 ≤ ∏ v, B v := Finset.prod_nonneg (fun v _ => hB v)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (norm_nonneg c) hpc) hpb
  refine ⟨M, R₀, hM, hR₀, ?_⟩
  intro x
  have hnorm (v : {v : InfinitePlace F // v.IsComplex}) :
      ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v‖ = ‖x.1 v.val‖ := by
    change ‖InfinitePlace.Completion.extensionEmbedding v.val (x.1 v.val)‖ = _
    exact (InfinitePlace.Completion.isometry_extensionEmbedding v.val).norm_map_of_map_zero
      (map_zero _) _
  have hp : (∏ v : {v : InfinitePlace F // v.IsComplex},
        (1 + ‖x.1 v.val‖ ^ 2) ^ (-(N : ℝ))) =
      ∏ v : InfinitePlace F, (1 + ‖x.1 v‖ ^ 2) ^ (-(N : ℝ)) := by
    let ev : InfinitePlace F ≃ {v : InfinitePlace F // v.IsComplex} :=
      ⟨fun v => ⟨v, A.complex_place v⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    exact (Finset.prod_equiv ev (fun _ => by simp) (fun _ _ => rfl)).symm
  rw [hf]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, norm_mul,
    norm_prod]
  by_cases hx : ∀ v : ↥A.Sf, ‖x.2 v‖ ≤ R₀
  · have harch : (∏ v, ‖gc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)‖) ≤
        (∏ v, C v) * ∏ v : InfinitePlace F,
          (1 + ‖x.1 v‖ ^ 2) ^ (-(N : ℝ)) := by
      rw [← hp, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro v _
      simpa only [hnorm] using hgc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)
    have hfin : (∏ v : ↥A.Sf, ‖gf v (x.2 v)‖) ≤ ∏ v, B v :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => hgb v (x.2 v))
    have hupper : 0 ≤ (∏ v, C v) * ∏ v : InfinitePlace F,
        (1 + ‖x.1 v‖ ^ 2) ^ (-(N : ℝ)) := mul_nonneg hpc (Finset.prod_nonneg (fun _ _ => by positivity))
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left harch (norm_nonneg c)) hfin
      (by positivity) (mul_nonneg (norm_nonneg c) hupper)
    simpa [radialFiniteEnvelopeRaw, hx, M, mul_assoc, mul_left_comm, mul_comm] using hh
  · obtain ⟨v, hv⟩ := not_forall.mp hx
    have hvz : gf v (x.2 v) = 0 :=
      hgzero v (x.2 v) ((hRR v).trans_lt (lt_of_not_ge hv))
    have hprod : (∏ v : ↥A.Sf, ‖gf v (x.2 v)‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvz])
    simp only [hprod, radialFiniteEnvelopeRaw, if_neg hx, mul_zero, le_refl]

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.NormSheets.RemainingCoordinateIntegrals
section






namespace DedekindZetaZeroFree.NormSheetRemainingCoordinates
noncomputable section
set_option linter.style.haveILetI false
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩
 local instance fieldUnitsBorel {K : Type*} [Field K] [TopologicalSpace K]
    [ContinuousInv₀ K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K),
    (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]⟩

local instance normOneMeasurable (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance normOneBorel (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

abbrev RemainingComplex (w : {v : InfinitePlace F // v.IsComplex}) :=
  {v : {v : InfinitePlace F // v.IsComplex} // v ≠ w}

abbrev RemainingUnits (A : SArithmeticData F)
    (w : {v : InfinitePlace F // v.IsComplex}) :=
  ((v : RemainingComplex w) → ℂˣ) × ((v : ↥A.Sf) → (v.val.adicCompletion F)ˣ)

def remainingUnitsHom (A : SArithmeticData F)
    (w : {v : InfinitePlace F // v.IsComplex}) : A.G →* RemainingUnits A w where
  toFun y := (fun v => Units.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex v.val.property).toMonoidHom
      (y.1 v.val.val), y.2)
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp

def remainingProjection (A : SArithmeticData F)
    (w : {v : InfinitePlace F // v.IsComplex}) : A.G1 →* RemainingUnits A w :=
  (remainingUnitsHom A w).comp A.G1.subtype

def rawSheetProjection (A : SArithmeticData F)
    (w : {v : InfinitePlace F // v.IsComplex}) (T : ℝ) (t : A.G1) :
    RemainingUnits A w :=
  remainingUnitsHom A w
    ((ProbeSheetFourierMellinBounds.localUnitsRaw A).symm (ProbeSheetFourierMellinBounds.sheetPointRaw A T t))

def remainingProductMeasure (A : SArithmeticData F)
    (w : {v : InfinitePlace F // v.IsComplex})
    (νComplex : RemainingComplex w → Measure ℂˣ)
    (νFinite : (v : ↥A.Sf) → Measure (v.val.adicCompletion F)ˣ) :
    Measure (RemainingUnits A w) :=
  (Measure.pi νComplex).prod (Measure.pi νFinite)

private theorem continuous_remainingUnitsHom (A : SArithmeticData F)
    (w : {v : InfinitePlace F // v.IsComplex}) : Continuous (remainingUnitsHom A w) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro v
    exact (Units.continuous_map
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex v.val.property).continuous).comp
        ((continuous_apply v.val.val).comp continuous_fst)
  · exact continuous_snd

private theorem rawSheetProjection_eq (A : SArithmeticData F)
    (w : {v : InfinitePlace F // v.IsComplex}) (T : ℝ) (t : A.G1) :
    rawSheetProjection A w T t = remainingProjection A w t *
      remainingUnitsHom A w ((ProbeSheetFourierMellinBounds.localUnitsRaw A).symm
        (ProbeSheetFourierMellinBounds.ellRaw A T)) := by
  simp [rawSheetProjection, ProbeSheetFourierMellinBounds.sheetPointRaw, remainingProjection,
    MonoidHom.comp_apply]

private theorem complex_norm (v : {v : InfinitePlace F // v.IsComplex}) (z : v.val.Completion) :
    ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex v.property z‖ = ‖z‖ := by
  have h := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex v.property).dist_eq z 0
  change dist (InfinitePlace.Completion.ringEquivComplexOfIsComplex v.property z)
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex v.property 0) = _ at h
  simpa [dist_zero_right] using h
 def fill (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (z : ℂˣ) (y : RemainingUnits A w) : A.G :=
  (fun v => Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v)).symm.toMonoidHom
    (if hv : v = w.val then z else y.1 ⟨⟨v, A.complex_place v⟩, by intro h; exact hv (congrArg Subtype.val h)⟩), y.2)
private theorem projection_fill (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (z : ℂˣ) (y : RemainingUnits A w) : remainingUnitsHom A w (fill A w z y) = y := by
  ext v
  · have hv : v.val.val ≠ w.val := fun h => v.property (Subtype.ext h)
    simp [remainingUnitsHom, fill, hv]
  · rfl
 theorem norm_fill (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (z : ℂˣ) (y : RemainingUnits A w) :
    A.norm (fill A w z y) = ‖z.val‖ ^ 2 *
      ((∏ v : RemainingComplex w, ‖(y.1 v).val‖ ^ 2) * ∏ v : ↥A.Sf, ‖(y.2 v).val‖) := by
  have he (v : InfinitePlace F) (u : ℂˣ) :
      ‖((Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v)).symm.toMonoidHom u).val)‖ = ‖u.val‖ := by
    rw [← complex_norm ⟨v, A.complex_place v⟩]
    simp
  unfold SArithmeticData.norm fill
  simp only [he]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w.val)]
  simp only [dif_pos rfl]
  rw [mul_assoc]
  congr 1
  congr 1
  have hprod : (∏ v ∈ Finset.univ.erase w.val,
    ‖(if hv : v = w.val then z else y.1 ⟨⟨v, A.complex_place v⟩, by intro h; exact hv (congrArg Subtype.val h)⟩).val‖ ^ 2) =
      ∏ v : {v : InfinitePlace F // v ≠ w.val}, ‖(y.1 ⟨⟨v.val, A.complex_place v.val⟩, by intro h; exact v.property (congrArg Subtype.val h)⟩).val‖ ^ 2 := by
    rw [Finset.prod_subtype (p := fun v => v ≠ w.val) (Finset.univ.erase w.val) (fun v => by simp)
      (fun v => ‖(if hv : v = w.val then z else y.1 ⟨⟨v, A.complex_place v⟩, by intro h; exact hv (congrArg Subtype.val h)⟩).val‖ ^ 2)]
    apply Finset.prod_congr rfl
    intro v hv
    simp [v.property]
  rw [hprod]
  let e : {v : InfinitePlace F // v ≠ w.val} ≃ RemainingComplex w :=
    { toFun := fun v => ⟨⟨v.val, A.complex_place v.val⟩, by intro h; exact v.property (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.val.val, fun h => v.property (Subtype.ext h)⟩
      left_inv := by intro; rfl
      right_inv := by intro; rfl }
  exact Fintype.prod_equiv e _ _ (fun v => rfl)
 def remNorm (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (y : RemainingUnits A w) : ℝ :=
  ((∏ v : RemainingComplex w, ‖(y.1 v).val‖ ^ 2) * ∏ v : ↥A.Sf, ‖(y.2 v).val‖)
private theorem remNorm_pos (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (y : RemainingUnits A w) : 0 < remNorm A w y :=
  mul_pos (Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.mpr (y.1 v).ne_zero) _)
    (Finset.prod_pos fun v _ => norm_pos_iff.mpr (y.2 v).ne_zero)
 def radius (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (y : RemainingUnits A w) : ℝ := Real.sqrt (remNorm A w y)⁻¹
 theorem radius_pos (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (y : RemainingUnits A w) : 0 < radius A w y := Real.sqrt_pos.mpr (inv_pos.mpr (remNorm_pos A w y))
 def radiusUnit (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (y : RemainingUnits A w) : ℂˣ :=
  Units.mk0 (radius A w y : ℂ) (Complex.ofReal_ne_zero.mpr (radius_pos A w y).ne')
 theorem norm_radiusUnit (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (y : RemainingUnits A w) : ‖(radiusUnit A w y).val‖ ^ 2 * remNorm A w y = 1 := by
  simp only [radiusUnit, Units.val_mk0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (radius_pos A w y)]
  rw [radius, Real.sq_sqrt (inv_nonneg.mpr (remNorm_pos A w y).le), inv_mul_cancel₀ (remNorm_pos A w y).ne']
 def remainingSection (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (y : RemainingUnits A w) : A.G1 :=
  ⟨fill A w (radiusUnit A w y) y, by
    change A.norm _ = 1
    rw [norm_fill]
    exact norm_radiusUnit A w y⟩
private theorem surjective_remainingProjection (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex}) :
    Function.Surjective (remainingProjection A w) := by
  intro y
  exact ⟨remainingSection A w y, projection_fill A w _ y⟩
private theorem fill_projection (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (t : A.G1) : fill A w
      (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property).toMonoidHom (t.val.1 w.val))
      (remainingProjection A w t) = t.val := by
  apply Prod.ext
  · funext v
    by_cases hv : v = w.val
    · subst v
      dsimp only [fill]
      rw [dif_pos rfl]
      apply Units.ext
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property).symm
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property) (t.val.1 w.val).val) = _
      exact ((InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property).symm_apply_apply _)
    · dsimp only [fill]
      rw [dif_neg hv]
      apply Units.ext
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v)).symm
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v)) (t.val.1 v).val) = _
      exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v)).symm_apply_apply _
  · rfl
private theorem continuous_fill (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex}) :
    Continuous (fun p : ℂˣ × RemainingUnits A w => fill A w p.1 p.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro v
    apply (Units.continuous_map
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place v)).symm.continuous).comp
    by_cases hv : v = w.val
    · simpa [fill, hv] using (continuous_fst : Continuous (fun p : ℂˣ × RemainingUnits A w => p.1))
    · simpa [fill, hv] using ((continuous_apply _).comp (continuous_fst.comp continuous_snd) :
        Continuous (fun p : ℂˣ × RemainingUnits A w => p.2.1 ⟨⟨v, A.complex_place v⟩, by intro h; exact hv (congrArg Subtype.val h)⟩))
  · exact continuous_snd.comp continuous_snd

private theorem continuous_radiusUnit (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex}) :
    Continuous (radiusUnit A w) := by
  have hn : Continuous (remNorm A w) := by unfold remNorm; fun_prop
  have hr : Continuous (radius A w) :=
    Real.continuous_sqrt.comp (hn.inv₀ fun y => (remNorm_pos A w y).ne')
  apply Units.continuous_iff.mpr
  constructor
  · exact Complex.continuous_ofReal.comp hr
  · change Continuous (fun y => (radius A w y : ℂ)⁻¹)
    exact (Complex.continuous_ofReal.comp hr).inv₀ fun y =>
      Complex.ofReal_ne_zero.mpr (radius_pos A w y).ne'
 def circleFill (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (p : Circle × RemainingUnits A w) : A.G1 :=
  ⟨fill A w (Circle.toUnits p.1 * radiusUnit A w p.2) p.2, by
    change A.norm _ = 1
    rw [norm_fill]
    simpa only [Units.val_mul, norm_mul, Circle.toUnits_apply, Units.val_mk0,
      Circle.norm_coe, one_mul, remNorm] using norm_radiusUnit A w p.2⟩
private theorem continuous_circleFill (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex}) :
    Continuous (circleFill A w) := by
  apply Continuous.subtype_mk
  change Continuous ((fun p : ℂˣ × RemainingUnits A w => fill A w p.1 p.2) ∘
    (fun x : Circle × RemainingUnits A w => (Circle.toUnits x.1 * radiusUnit A w x.2, x.2)))
  apply (continuous_fill A w).comp
  apply Continuous.prodMk _ continuous_snd
  apply Continuous.mul _ ((continuous_radiusUnit A w).comp continuous_snd)
  apply Continuous.comp _ continuous_fst
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_subtype_val
  · exact continuous_subtype_val.inv₀ fun z => Circle.coe_ne_zero z
private theorem projection_circleFill (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (p : Circle × RemainingUnits A w) : remainingProjection A w (circleFill A w p) = p.2 :=
  projection_fill A w _ _
private theorem circleFill_covers (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (t : A.G1) : ∃ z : Circle, circleFill A w (z, remainingProjection A w t) = t := by
  let y := remainingProjection A w t
  let u := Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.property).toMonoidHom (t.val.1 w.val)
  have hn : ‖u.val‖ ^ 2 * remNorm A w y = 1 := by
    change ‖u.val‖ ^ 2 * ((∏ v : RemainingComplex w, ‖(y.1 v).val‖ ^ 2) * ∏ v : ↥A.Sf, ‖(y.2 v).val‖) = 1
    rw [← norm_fill, fill_projection]
    exact t.property
  have hr := norm_radiusUnit A w y
  have hu : ‖u.val‖ = radius A w y := by
    have heq : ‖u.val‖ ^ 2 = radius A w y ^ 2 := by
      apply (mul_right_cancel₀ (remNorm_pos A w y).ne')
      simpa only [radiusUnit, Units.val_mk0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (radius_pos A w y)] using hn.trans hr.symm
    nlinarith [norm_nonneg u.val, radius_pos A w y]
  let z : Circle := ⟨(u / radiusUnit A w y).val, by
    apply mem_sphere_zero_iff_norm.mpr
    simp only [ Units.val_div_eq_div_val, norm_div, radiusUnit, Units.val_mk0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_pos A w y), hu,
      div_self (radius_pos A w y).ne']⟩
  refine ⟨z, Subtype.ext ?_⟩
  have hz : Circle.toUnits z = u / radiusUnit A w y := Units.ext rfl
  change fill A w (Circle.toUnits z * radiusUnit A w y) y = t.val
  rw [hz, div_mul_cancel]
  exact fill_projection A w t
private theorem compact_preimage_remainingProjection (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (K : Set (RemainingUnits A w)) (hK : IsCompact K) :
    IsCompact (remainingProjection A w ⁻¹' K) := by
  have heq : remainingProjection A w ⁻¹' K = circleFill A w '' (Set.univ ×ˢ K) := by
    ext t
    constructor
    · intro ht
      obtain ⟨z, hz⟩ := circleFill_covers A w t
      exact ⟨(z, remainingProjection A w t), ⟨Set.mem_univ _, ht⟩, hz⟩
    · rintro ⟨p, hp, rfl⟩
      simpa only [Set.mem_preimage, projection_circleFill] using hp.2
  rw [heq]
  exact (isCompact_univ.prod hK).image (continuous_circleFill A w)

theorem raw_remaining_projection_haar
    (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (dt : @Measure A.G1 (borel _))
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (νComplex : RemainingComplex w → Measure ℂˣ)
    (hνComplex : ∀ v, (νComplex v).IsHaarMeasure)
    (νFinite : (v : ↥A.Sf) → Measure (v.val.adicCompletion F)ˣ)
    (hνFinite : ∀ v, (νFinite v).IsHaarMeasure) :
    Continuous (remainingProjection A w) ∧
    Function.Surjective (remainingProjection A w) ∧
    IsCompact ((remainingProjection A w).ker : Set A.G1) ∧
    Filter.Tendsto (remainingProjection A w) (Filter.cocompact A.G1)
      (Filter.cocompact (RemainingUnits A w)) ∧
    ∃ c : ℝ≥0, c ≠ 0 ∧
      Measure.map (remainingProjection A w) dt =
        c • remainingProductMeasure A w νComplex νFinite ∧
      ∀ T : ℝ, 0 < T →
        Measure.map (rawSheetProjection A w T) dt =
          c • remainingProductMeasure A w νComplex νFinite  := by
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : ∀ v : ↥A.Sf, TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    fun v => TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI : ∀ v : ↥A.Sf, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  letI : ∀ v : ↥A.Sf, SecondCountableTopology (v.val.adicCompletion F)ᵐᵒᵖ :=
    fun v => MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : ∀ v : ↥A.Sf, SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    fun v => Units.isEmbedding_embedProduct.secondCountableTopology
  letI := hdt
  letI : ∀ v, (νComplex v).IsHaarMeasure := hνComplex
  letI : ∀ v, (νFinite v).IsHaarMeasure := hνFinite
  letI : ∀ v, SigmaFinite (νComplex v) := fun v => inferInstance
  letI : ∀ v, SigmaFinite (νFinite v) := fun v => inferInstance
  have hp : Continuous (remainingProjection A w) :=
    (continuous_remainingUnitsHom A w).comp continuous_subtype_val
  have hs : Function.Surjective (remainingProjection A w) := surjective_remainingProjection A w
  have hk : IsCompact ((remainingProjection A w).ker : Set A.G1) :=
    compact_preimage_remainingProjection A w {1} isCompact_singleton
  have ht : Filter.Tendsto (remainingProjection A w) (Filter.cocompact A.G1)
      (Filter.cocompact (RemainingUnits A w)) := by
    apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
    intro K hK
    exact (compact_preimage_remainingProjection A w K hK).compl_mem_cocompact
  letI : (remainingProductMeasure A w νComplex νFinite).IsHaarMeasure := by
    unfold remainingProductMeasure
    infer_instance
  letI : (Measure.map (remainingProjection A w) dt).IsHaarMeasure :=
    Measure.isHaarMeasure_map dt (remainingProjection A w) hp hs ht
  let c := Measure.haarScalarFactor (Measure.map (remainingProjection A w) dt)
    (remainingProductMeasure A w νComplex νFinite)
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  have hm : Measure.map (remainingProjection A w) dt =
      c • remainingProductMeasure A w νComplex νFinite :=
    Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨hp, hs, hk, ht, c, hc, hm, ?_⟩
  intro T hT
  have heq : rawSheetProjection A w T =
      (fun y => remainingUnitsHom A w ((ProbeSheetFourierMellinBounds.localUnitsRaw A).symm
        (ProbeSheetFourierMellinBounds.ellRaw A T)) * y) ∘ remainingProjection A w := by
    funext t
    rw [rawSheetProjection_eq, mul_comm]
    rfl
  rw [heq, ← Measure.map_map (measurable_const_mul _) hp.measurable,
    hm, Measure.map_smul, map_mul_left_eq_self]
  exact (measurable_const_mul _).aemeasurable

theorem raw_remaining_tensor_integral_bound
    (A : SArithmeticData F) (w : {v : InfinitePlace F // v.IsComplex})
    (dt : @Measure A.G1 (borel _))
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (aComplex : {v : InfinitePlace F // v.IsComplex} → ℂ → ℝ)
    (aFinite : (v : ↥A.Sf) → v.val.adicCompletion F → ℝ)
    (hComplexContinuous : ∀ v, Continuous (aComplex v))
    (hFiniteContinuous : ∀ v, Continuous (aFinite v))
    (hComplexNonneg : ∀ v z, 0 ≤ aComplex v z)
    (hFiniteNonneg : ∀ v z, 0 ≤ aFinite v z)
    (νComplex : RemainingComplex w → Measure ℂˣ)
    (hνComplex : ∀ v, (νComplex v).IsHaarMeasure)
    (νFinite : (v : ↥A.Sf) → Measure (v.val.adicCompletion F)ˣ)
    (hνFinite : ∀ v, (νFinite v).IsHaarMeasure)
    (hComplexIntegrable : ∀ v : RemainingComplex w,
      Integrable (fun z : ℂˣ => aComplex v.val z.val) (νComplex v))
    (hFiniteIntegrable : ∀ v : ↥A.Sf,
      Integrable (fun z : (v.val.adicCompletion F)ˣ => aFinite v z.val) (νFinite v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 0 < T →
      Integrable (fun t : A.G1 =>
        (∏ v ∈ Finset.univ.erase w,
          aComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F
            (ProbeSheetFourierMellinBounds.sheetPointRaw A T t).val.1).2 v)) *
        ∏ v : ↥A.Sf, aFinite v ((ProbeSheetFourierMellinBounds.sheetPointRaw A T t).val.2 v)) dt ∧
      (∫ t : A.G1,
        (∏ v ∈ Finset.univ.erase w,
          aComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F
            (ProbeSheetFourierMellinBounds.sheetPointRaw A T t).val.1).2 v)) *
        ∏ v : ↥A.Sf, aFinite v ((ProbeSheetFourierMellinBounds.sheetPointRaw A T t).val.2 v) ∂dt) ≤ B := by
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : ∀ v : ↥A.Sf, TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    fun v => TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI : ∀ v : ↥A.Sf, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  letI : ∀ v : ↥A.Sf, SecondCountableTopology (v.val.adicCompletion F)ᵐᵒᵖ :=
    fun v => MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : ∀ v : ↥A.Sf, SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    fun v => Units.isEmbedding_embedProduct.secondCountableTopology
  letI := hdt
  letI : ∀ v, (νComplex v).IsHaarMeasure := hνComplex
  letI : ∀ v, (νFinite v).IsHaarMeasure := hνFinite
  letI : ∀ v, SigmaFinite (νComplex v) := fun v => inferInstance
  letI : ∀ v, SigmaFinite (νFinite v) := fun v => inferInstance
  let f : RemainingUnits A w → ℝ := fun y =>
    (∏ v : RemainingComplex w, aComplex v.val (y.1 v).val) *
      ∏ v : ↥A.Sf, aFinite v (y.2 v).val
  have hf : Integrable f (remainingProductMeasure A w νComplex νFinite) :=
    (Integrable.fintype_prod hComplexIntegrable).mul_prod
      (Integrable.fintype_prod_dep hFiniteIntegrable)
  have hfcont : Continuous f := by
    apply Continuous.mul
    · exact continuous_finsetProd _ fun v _ =>
        (hComplexContinuous v.val).comp
          (Units.continuous_val.comp ((continuous_apply v).comp continuous_fst))
    · exact continuous_finsetProd _ fun v _ =>
        (hFiniteContinuous v).comp
          (Units.continuous_val.comp ((continuous_apply v).comp continuous_snd))
  obtain ⟨hp, _, _, _, c, hc, _, hmap⟩ :=
    raw_remaining_projection_haar A w dt hdt νComplex hνComplex νFinite hνFinite
  refine ⟨(c : ℝ) * (∫ y, f y ∂remainingProductMeasure A w νComplex νFinite), ?_, ?_⟩
  · apply mul_nonneg c.coe_nonneg
    apply integral_nonneg
    intro y
    exact mul_nonneg (Finset.prod_nonneg fun v _ => hComplexNonneg v.val _)
      (Finset.prod_nonneg fun v _ => hFiniteNonneg v _)
  · intro T hT
    have hpT : Continuous (rawSheetProjection A w T) := by
      change Continuous (fun t => rawSheetProjection A w T t)
      simp_rw [rawSheetProjection_eq]
      exact hp.mul continuous_const
    have hfmap : Integrable f (Measure.map (rawSheetProjection A w T) dt) := by
      rw [hmap T hT]
      exact hf.smul_measure_nnreal
    have heq : (fun t : A.G1 =>
        (∏ v ∈ Finset.univ.erase w,
          aComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F
            (ProbeSheetFourierMellinBounds.sheetPointRaw A T t).val.1).2 v)) *
        ∏ v : ↥A.Sf, aFinite v ((ProbeSheetFourierMellinBounds.sheetPointRaw A T t).val.2 v)) =
        f ∘ rawSheetProjection A w T := by
      funext t
      dsimp [f, Function.comp_def]
      congr 1
      exact Finset.prod_subtype _ (fun v => by simp) _
    rw [heq]
    refine ⟨hfmap.comp_measurable hpT.measurable, ?_⟩
    have hi := integral_map (μ := dt) hpT.measurable.aemeasurable
      hfcont.aestronglyMeasurable
    rw [hmap T hT, integral_smul_nnreal_measure] at hi
    exact le_of_eq hi.symm

end
end DedekindZetaZeroFree.NormSheetRemainingCoordinates

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.TensorSheetBounds
section







namespace DedekindZetaZeroFree.SchwartzNormSheetEnvelope
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

theorem raw_sheet_modulus (A : SArithmeticData F) (T : ℝ) (hT : 0 < T) (t : A.G1) :
    ProbeWeight.modulus F A.Sf (ProbeSheetFourierMellinBounds.sheetPointRaw A T t) = T := by
  have hm (x y : A.G) : A.norm (x * y) = A.norm x * A.norm y := by
    simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
      Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
    ring
  unfold ProbeSheetFourierMellinBounds.sheetPointRaw ProbeSheetFourierMellinBounds.ellRaw
  rw [dif_pos hT, ← map_mul]
  change A.norm (t.val * A.radialSection T hT) = T
  rw [hm, show A.norm t.val = 1 from t.property, A.norm_radialSection, one_mul]

theorem raw_sheet_continuous (A : SArithmeticData F) (T : ℝ) (hT : 0 < T) :
    Continuous (fun t : A.G1 => (ProbeSheetFourierMellinBounds.sheetPointRaw A T t).val) := by
  have he : Continuous (ProbeSheetFourierMellinBounds.localUnitsRaw A) := by
    change Continuous (Homeomorph.prodUnits.symm ∘
      (ContinuousMulEquiv.piUnits.symm.toHomeomorph.prodCongr
        ContinuousMulEquiv.piUnits.symm.toHomeomorph))
    fun_prop
  simp only [ProbeSheetFourierMellinBounds.sheetPointRaw, ProbeSheetFourierMellinBounds.ellRaw, dif_pos hT,
    Units.val_mul]
  exact (Units.continuous_val.comp (he.comp continuous_subtype_val)).mul continuous_const

theorem complex_product_modulus (A : SArithmeticData F)
    (y : (SLocalProduct F A.Sf)ˣ) :
    ProbeWeight.modulus F A.Sf y =
      (∏ v : {v : InfinitePlace F // v.IsComplex},
        ‖((InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).2 v)‖ ^ (2 : ℕ)) *
      ∏ v : ↥A.Sf, ‖y.val.2 v‖ := by
  unfold ProbeWeight.modulus
  congr 1
  apply Fintype.prod_equiv (Equiv.subtypeUnivEquiv A.complex_place).symm
  intro v
  change ‖y.val.1 v‖ ^ 2 = ‖InfinitePlace.Completion.extensionEmbedding v (y.val.1 v)‖ ^ 2
  have hn := (InfinitePlace.Completion.isometry_extensionEmbedding v).dist_eq (y.val.1 v) 0
  simpa only [map_zero, dist_zero_right] using congrArg (fun r : ℝ => r ^ 2) hn.symm

end
end DedekindZetaZeroFree.SchwartzNormSheetEnvelope

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.RadialEnvelopeNormSheetBounds
section







namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

lemma raw_radial_envelope_nonneg (A : SArithmeticData F) (N : ℕ) (R : ℝ)
    (x : SLocalProduct F A.Sf) : 0 ≤ radialFiniteEnvelopeRaw A N R x := by
  unfold radialFiniteEnvelopeRaw
  apply mul_nonneg
  · exact Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
  · split_ifs <;> norm_num

namespace EnvelopeSheetPrivate
open Set

private lemma scalar_integrable (σ : ℝ) (N : ℕ) (hs : 0 < σ) (hN : σ < N) :
    IntegrableOn (fun r : ℝ => r ^ (2*σ-1) * (1+r^2)^(-(N:ℝ))) (Ioi 0) := by
  have hm : Measurable (fun r : ℝ => r ^ (2*σ-1) * (1+r^2)^(-(N:ℝ))) := by fun_prop
  have hn : IntegrableOn (fun r : ℝ => r ^ (2*σ-1) * (1+r^2)^(-(N:ℝ))) (Ioc 0 1) := by
    have hi : IntegrableOn (fun r : ℝ => r ^ (2*σ-1)) (Ioo 0 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 1)]
      linarith
    have hi' : IntegrableOn (fun r : ℝ => r ^ (2*σ-1)) (Ioc 0 1) := hi.congr_set_ae Ioo_ae_eq_Ioc.symm
    apply hi'.mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ r ^ (2*σ-1) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (neg_nonpos.mpr (Nat.cast_nonneg N))
      _ = _ := mul_one _
  have hf : IntegrableOn (fun r : ℝ => r ^ (2*σ-1) * (1+r^2)^(-(N:ℝ))) (Ioi 1) := by
    have hi := integrableOn_Ioi_rpow_of_lt (a := 2*σ-1-2*N) (c := 1) (by linarith) (by norm_num)
    apply hi.mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans (by norm_num) hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ r ^ (2*σ-1) * (r^2)^(-(N:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg N))
      _ = r ^ (2*σ-1-2*N) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
        congr 1
        ring
  simpa only [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)] using hn.union hf

private lemma complex_integrable (σ : ℝ) (N : ℕ) (hs : 0 < σ) (hN : σ < N) :
    Integrable (fun z : ℂ => (1+‖z‖^2)^(-(N:ℝ)) * (‖z‖^2)^σ)
      (volume.withDensity (fun z : ℂ => ENNReal.ofReal ((Real.pi*‖z‖^2)⁻¹))) := by
  have hd : Measurable (fun z : ℂ => ENNReal.ofReal ((Real.pi*‖z‖^2)⁻¹)) := by fun_prop
  rw [integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have hi : Integrable (fun z : ℂ => ‖z‖ ^ (2*σ-2) * (1+‖z‖^2)^(-(N:ℝ))) volume := by
    apply (integrable_fun_norm_addHaar (E := ℂ) (f := fun r : ℝ => r ^ (2*σ-2) * (1+r^2)^(-(N:ℝ))) volume).mpr
    have h := scalar_integrable σ N hs hN
    apply h.congr_fun _ measurableSet_Ioi
    intro r hr
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    rw [← mul_assoc]
    conv_rhs => lhs; lhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 2
    ring
  apply (hi.const_mul Real.pi⁻¹).congr
  filter_upwards [(volume : Measure ℂ).ae_ne 0] with z hz
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp : (‖z‖^2)^σ / (‖z‖^2) = ‖z‖ ^ (2*σ-2) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz0.le,
      ← Real.rpow_sub hz0]
    norm_num

  rw [mul_inv_rev]
  calc
    _ = Real.pi⁻¹ * (((‖z‖^2)^σ / (‖z‖^2)) * (1+‖z‖^2)^(-(N:ℝ))) := by rw [hp]
    _ = _ := by ring

 def cutoff (v : HeightOneSpectrum (𝓞 F)) (R : ℝ) (z : v.adicCompletion F) : ℝ :=
  if ‖z‖ ≤ R then 1 else 0
private lemma cutoff_lc (v : HeightOneSpectrum (𝓞 F)) (R : ℝ) (hR : 0 < R) :
    IsLocallyConstant (cutoff v R) := by
  have hc := IsUltrametricDist.isClopen_closedBall (0 : v.adicCompletion F) hR.ne'
  have hl := ((LocallyConstant.const (v.adicCompletion F) (1 : ℝ)).indicator hc).isLocallyConstant
  convert hl using 1
  funext z
  change cutoff v R z = (Metric.closedBall (0 : v.adicCompletion F) R).indicator (fun _ => (1 : ℝ)) z
  simp [Set.indicator, Metric.mem_closedBall, dist_zero_right, cutoff]
set_option maxHeartbeats 800000 in
private lemma cutoff_integrable (v : HeightOneSpectrum (𝓞 F)) (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
    (ν : Measure (v.adicCompletion F)ˣ) [ν.IsHaarMeasure] :
    Integrable (fun z : (v.adicCompletion F)ˣ => cutoff v R z.val * ‖z.val‖ ^ σ) ν := by
  let g : v.adicCompletion F → ℂ := fun z => (cutoff v R z : ℂ)
  have hl : IsLocallyConstant g := by
    exact (cutoff_lc v R hR).comp Complex.ofReal
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : v.adicCompletion F) R)
    intro z hz
    change (cutoff v R z : ℂ) = 0
    simp [cutoff, show ¬ ‖z‖ ≤ R from by simpa [Metric.mem_closedBall, dist_zero_right] using hz]
  have hi := (DedekindZetaZeroFree.ProbeSheetGlobalIntegrability.finiteUnitsMellin_integrable F v g hl hc ν (σ : ℂ) (by simpa using hσ)).norm
  convert hi using 1
  funext z
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr z.ne_zero)]
  simp only [Complex.ofReal_re, g, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by dsimp [cutoff]; split_ifs <;> norm_num)]

private lemma complex_units_integrable (σ : ℝ) (N : ℕ) (hs : 0 < σ) (hN : σ < N)
    (ν : Measure ℂˣ) [ν.IsHaarMeasure] :
    Integrable (fun z : ℂˣ => (1+‖z.val‖^2)^(-(N:ℝ)) * (‖z.val‖^2)^σ) ν := by
  letI : BorelSpace ℂˣ := ⟨by
    change (borel ℂ).comap Units.val = borel _
    rw [← borel_comap, ← Units.isOpenEmbedding_val.isEmbedding.isInducing.eq_induced]⟩
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let μ₀ : Measure ℂˣ := Measure.comap Units.val
    (volume.withDensity (fun z : ℂ => ENNReal.ofReal ((Real.pi*‖z‖^2)⁻¹)))
  letI : μ₀.IsHaarMeasure := complexUnits_density_isHaarMeasure volume
  have hi : Integrable (fun z : ℂˣ => (1+‖z.val‖^2)^(-(N:ℝ)) * (‖z.val‖^2)^σ) μ₀ :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding.integrableOn_range_iff_comap.mp
      (complex_integrable σ N hs hN).integrableOn
  rw [Measure.isMulLeftInvariant_eq_smul ν μ₀]
  exact hi.smul_measure ENNReal.coe_ne_top

private lemma weighted_bound (σ : ℝ) (N : ℕ) (hs : 0 < σ) (hN : σ < N) (r : ℝ) (hr : 0 ≤ r) :
    (1+r)^(-(N:ℝ)) * r^σ ≤ 1 := by
  by_cases hr1 : r ≤ 1
  · calc
      _ ≤ 1 * 1 := mul_le_mul
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg N)))
        (Real.rpow_le_one hr hr1 hs.le) (by positivity) (by norm_num)
      _ = _ := one_mul _
  · have hr0 : 0 < r := lt_trans (by norm_num) (lt_of_not_ge hr1)
    calc
      _ ≤ r^(-(N:ℝ)) * r^σ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg N))) (by positivity)
      _ = r^(-(N:ℝ)+σ) := (Real.rpow_add hr0 _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge hr1)) (by linarith)

private lemma weighted_identity (A : SArithmeticData F) (N : ℕ) (R σ : ℝ)
    (y : (SLocalProduct F A.Sf)ˣ) :
    radialFiniteEnvelopeRaw A N R y.val * (ProbeWeight.modulus F A.Sf y)^σ =
      (∏ v : {v : InfinitePlace F // v.IsComplex},
        (1+‖((InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).2 v)‖^2)^(-(N:ℝ)) *
        (‖((InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).2 v)‖^2)^σ) *
      ∏ v : ↥A.Sf, cutoff v.val R (y.val.2 v) * ‖y.val.2 v‖^σ := by
  have hc : (if ∀ v : ↥A.Sf, ‖y.val.2 v‖ ≤ R then (1 : ℝ) else 0) =
      ∏ v : ↥A.Sf, cutoff v.val R (y.val.2 v) := by
    by_cases h : ∀ v : ↥A.Sf, ‖y.val.2 v‖ ≤ R
    · simp [h, cutoff]
    · obtain ⟨v, hv⟩ := not_forall.mp h
      rw [if_neg h]
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [cutoff, hv])).symm
  have he : (∏ v : InfinitePlace F, (1+‖y.val.1 v‖^2)^(-(N:ℝ))) =
      ∏ v : {v : InfinitePlace F // v.IsComplex},
        (1+‖((InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).2 v)‖^2)^(-(N:ℝ)) := by
    apply Fintype.prod_equiv (Equiv.subtypeUnivEquiv A.complex_place).symm
    intro v
    have hn := (InfinitePlace.Completion.isometry_extensionEmbedding v).dist_eq (y.val.1 v) 0
    change (1+‖y.val.1 v‖^2)^(-(N:ℝ)) =
      (1+‖InfinitePlace.Completion.extensionEmbedding v (y.val.1 v)‖^2)^(-(N:ℝ))
    have hn' : ‖InfinitePlace.Completion.extensionEmbedding v (y.val.1 v)‖ = ‖y.val.1 v‖ := by
      simpa only [map_zero, dist_zero_right] using hn
    rw [hn']
  unfold radialFiniteEnvelopeRaw
  rw [hc, he, SchwartzNormSheetEnvelope.complex_product_modulus,
    Real.mul_rpow (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)),
    ← Real.finsetProd_rpow _ _ (fun _ _ => sq_nonneg _),
    ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _)]
  simp only [Finset.prod_mul_distrib]
  ring

end EnvelopeSheetPrivate

set_option maxHeartbeats 1000000 in

theorem raw_radial_envelope_sheet_bounds
    (A : SArithmeticData F)
    (dt : @Measure A.G1 (borel _))
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (σ : ℝ) (N : ℕ) (R : ℝ)
    (hσ : 0 < σ) (hN : σ < (N : ℝ)) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      Integrable (fun t => radialFiniteEnvelopeRaw A N R
        (sheetPointRaw A T t).val) dt ∧
      (∫ t, radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val ∂dt) ≤
        C * T ^ (-σ) := by
  letI : MeasurableSpace A.G1 := borel _
  letI : BorelSpace A.G1 := ⟨rfl⟩
  letI : BorelSpace ℂˣ := ⟨by
    change (borel ℂ).comap Units.val = borel _
    rw [← borel_comap, ← Units.isOpenEmbedding_val.isEmbedding.isInducing.eq_induced]⟩
  letI (v : ↥A.Sf) : BorelSpace (v.val.adicCompletion F)ˣ := ⟨by
    change (borel (v.val.adicCompletion F)).comap Units.val = borel _
    rw [← borel_comap, ← Units.isOpenEmbedding_val.isEmbedding.isInducing.eq_induced]⟩
  let w : {v : InfinitePlace F // v.IsComplex} :=
    ⟨Classical.arbitrary _, A.complex_place _⟩
  let ac := fun (_ : {v : InfinitePlace F // v.IsComplex}) (z : ℂ) =>
    (1+‖z‖^2)^(-(N:ℝ)) * (‖z‖^2)^σ
  let af := fun (v : ↥A.Sf) (z : v.val.adicCompletion F) =>
    EnvelopeSheetPrivate.cutoff v.val R z * ‖z‖^σ
  have hcc : ∀ v, Continuous (ac v) := by
    intro v
    exact ((continuous_const.add (continuous_norm.pow 2)).rpow_const (fun z : ℂ => Or.inl (ne_of_gt (show 0 < (1 : ℝ) + ‖z‖^2 by positivity)))).mul
      ((continuous_norm.pow 2).rpow_const (fun _ => Or.inr hσ.le))
  have hfc : ∀ v, Continuous (af v) := by
    intro v
    exact (EnvelopeSheetPrivate.cutoff_lc v.val R hR).continuous.mul
      (continuous_norm.rpow_const (fun _ => Or.inr hσ.le))
  have hcpos : ∀ v z, 0 ≤ ac v z := by intros; positivity
  have hfpos : ∀ v z, 0 ≤ af v z := by
    intro v z
    dsimp [af, EnvelopeSheetPrivate.cutoff]
    split_ifs <;> positivity
  obtain ⟨B, hB, hmass⟩ := NormSheetRemainingCoordinates.raw_remaining_tensor_integral_bound
    A w dt hdt ac af hcc hfc hcpos hfpos
    (fun _ => Measure.haar) (by intro v; infer_instance)
    (fun _ => Measure.haar) (by intro v; infer_instance)
    (fun _ => EnvelopeSheetPrivate.complex_units_integrable σ N hσ hN Measure.haar)
    (fun v => EnvelopeSheetPrivate.cutoff_integrable v.val R σ hR hσ Measure.haar)
  let M := fun T (t : A.G1) =>
    (∏ v ∈ Finset.univ.erase w, ac v
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F (sheetPointRaw A T t).val.1).2 v)) *
    ∏ v : ↥A.Sf, af v ((sheetPointRaw A T t).val.2 v)
  have hMpos : ∀ T t, 0 ≤ M T t := by
    intro T t
    exact mul_nonneg (Finset.prod_nonneg fun v _ => hcpos v _)
      (Finset.prod_nonneg fun v _ => hfpos v _)
  have hbound : ∀ T, 0 < T → ∀ t : A.G1,
      radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val ≤ T^(-σ) * M T t := by
    intro T hT t
    have he := EnvelopeSheetPrivate.weighted_identity A N R σ (sheetPointRaw A T t)
    rw [SchwartzNormSheetEnvelope.raw_sheet_modulus A T hT t] at he
    change radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val * T^σ =
      (∏ v, ac v ((InfiniteAdeleRing.ringEquiv_mixedSpace F
        (sheetPointRaw A T t).val.1).2 v)) * ∏ v, af v ((sheetPointRaw A T t).val.2 v) at he
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at he
    have hw : ac w ((InfiniteAdeleRing.ringEquiv_mixedSpace F
      (sheetPointRaw A T t).val.1).2 w) ≤ 1 :=
      EnvelopeSheetPrivate.weighted_bound σ N hσ hN _ (sq_nonneg _)
    have hh : radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val * T^σ ≤ M T t := by
      rw [he]
      calc
        _ = ac w ((InfiniteAdeleRing.ringEquiv_mixedSpace F
          (sheetPointRaw A T t).val.1).2 w) * M T t := by dsimp [M]; ring
        _ ≤ 1 * M T t := mul_le_mul_of_nonneg_right hw (hMpos T t)
        _ = _ := one_mul _
    have hd := (le_div_iff₀ (Real.rpow_pos_of_pos hT σ)).mpr hh
    simpa only [div_eq_mul_inv, Real.rpow_neg hT.le, mul_comm] using hd
  have hmeas : ∀ T, 0 < T → AEStronglyMeasurable
      (fun t : A.G1 => radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val) dt := by
    intro T hT
    apply Measurable.aestronglyMeasurable
    have hs := SchwartzNormSheetEnvelope.raw_sheet_continuous A T hT
    have ha (v : InfinitePlace F) : Continuous (fun t : A.G1 => ‖(sheetPointRaw A T t).val.1 v‖) :=
      ((continuous_apply v).comp (continuous_fst.comp hs)).norm
    have hf (v : ↥A.Sf) : Continuous (fun t : A.G1 => ‖(sheetPointRaw A T t).val.2 v‖) :=
      ((continuous_apply v).comp (continuous_snd.comp hs)).norm
    unfold radialFiniteEnvelopeRaw
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun v _ =>
        (continuous_const.add ((ha v).pow 2)).measurable.pow_const _)
    · apply measurable_const.ite _ measurable_const
      simpa only [Set.setOf_forall] using (MeasurableSet.iInter (fun v : ↥A.Sf =>
        measurableSet_le (hf v).measurable (measurable_const (a := R))))
  refine ⟨B, hB, ?_⟩
  intro T hT
  have hi : Integrable (fun t => T^(-σ) * M T t) dt := (hmass T hT).1.const_mul _
  have hf : Integrable (fun t => radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val) dt :=
    hi.mono' (hmeas T hT) (Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_of_nonneg (raw_radial_envelope_nonneg A N R _)]
      exact hbound T hT t))
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ t, T^(-σ) * M T t ∂dt := integral_mono hf hi (hbound T hT)
    _ = T^(-σ) * ∫ t, M T t ∂dt := integral_const_mul _ _
    _ ≤ T^(-σ) * B := mul_le_mul_of_nonneg_left (hmass T hT).2 (Real.rpow_nonneg hT.le _)
    _ = _ := mul_comm _ _

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.ArchimedeanHaarTensorDisintegration
section






namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.RadialIsolation
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

abbrev RemainingCoordinates {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F) :=
  ((w : {w : InfinitePlace F // w ≠ v}) → w.val.Completionˣ) ×
    ((w : S) → (w.val.adicCompletion F)ˣ)

local instance {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F) :
    MeasurableSpace (RemainingCoordinates S v) := borel _

 local instance instBorelSpaceHaarDisintegrationRealUnits : BorelSpace ℝˣ := ⟨by
  change MeasurableSpace.comap Units.val (borel ℝ) = borel ℝˣ
  rw [Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
private theorem real_addHaar_map_mul (μ : Measure ℝ) [μ.IsAddHaarMeasure] (c : ℝ) (hc : c ≠ 0) :
    μ.map (fun x => c*x) = (ENNReal.ofReal |c|)⁻¹ • μ := by
  let L : ℝ →ₗ[ℝ] ℝ := LinearMap.mulLeft ℝ c
  have hdet : L.det = c := by
    exact LinearMap.det_mulLeft _
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ
    (f := L) (by rwa [hdet])
  convert hmap using 1
  · rfl
  · rw [hdet, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc)]

private theorem realUnits_density_left (μ : Measure ℝ) [μ.IsAddHaarMeasure] :
    (Measure.comap Units.val
      (μ.withDensity (fun x : ℝ => ENNReal.ofReal (|x|⁻¹)))).IsMulLeftInvariant := by
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).measurableEmbedding
  let D := fun x : ℝ => ENNReal.ofReal (|x|⁻¹)
  have hD : Measurable D := by dsimp [D]; fun_prop
  constructor
  intro g
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change (μ.withDensity D).comap Units.val ((fun x => g * x) ⁻¹' s) =
    (μ.withDensity D).comap Units.val s
  rw [ev.comap_apply, ev.comap_apply]
  have hpre : Units.val '' ((fun x => g * x) ⁻¹' s) =
      (fun x : ℝ => (g : ℝ) * x) ⁻¹' (Units.val '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨g * u, hu, by simp⟩
    · rintro ⟨u, hu, he⟩
      refine ⟨g⁻¹ * u, ?_, ?_⟩
      · simpa using hu
      · change ((g⁻¹ * u : ℝˣ) : ℝ) = x
        simp only [Units.val_mul]
        rw [he]; simp
  rw [hpre, withDensity_apply _ (by exact (ev.measurableSet_image.mpr hs).preimage (by fun_prop)),
    withDensity_apply _ (ev.measurableSet_image.mpr hs)]
  have hscale := real_addHaar_map_mul μ (g : ℝ) g.ne_zero
  have hmul (x : ℝ) : D ((g : ℝ) * x) = (ENNReal.ofReal |(g : ℝ)|)⁻¹ * D x := by
    dsimp [D]
    rw [abs_mul, mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (abs_pos.mpr g.ne_zero)]
  have hm := setLIntegral_map (μ := μ) (g := fun x : ℝ => (g : ℝ) * x)
    (s := Units.val '' s) (ev.measurableSet_image.mpr hs) hD (by fun_prop)
  rw [hscale, Measure.restrict_smul, lintegral_smul_measure] at hm
  simp only [ENNReal.smul_def, smul_eq_mul] at hm
  simp_rw [hmul] at hm
  rw [lintegral_const_mul _ hD] at hm
  exact (ENNReal.mul_right_inj (by simp) (by simp [abs_pos.mpr g.ne_zero])).mp hm.symm

private theorem realUnits_density_isHaarMeasure (μ : Measure ℝ) [μ.IsAddHaarMeasure] :
    (Measure.comap Units.val
      (μ.withDensity (fun x : ℝ => ENNReal.ofReal (|x|⁻¹)))).IsHaarMeasure := by
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).measurableEmbedding
  let D := fun x : ℝ => ENNReal.ofReal (|x|⁻¹)
  have hD : Measurable D := by dsimp [D]; fun_prop
  letI := realUnits_density_left μ
  obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds (1 : ℝˣ)
  have hint : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hKmem⟩
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK hint
  · rw [ev.comap_apply]
    change (μ.withDensity D) (Units.val '' K) ≠ 0
    apply mt (withDensity_apply_eq_zero (μ := μ) (s := Units.val '' K) hD).mp
    have heq : {x | D x ≠ 0} ∩ (Units.val '' K) = Units.val '' K := by
      apply Set.inter_eq_right.mpr
      rintro x ⟨u, hu, rfl⟩
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr u.ne_zero))).ne'
    rw [heq]
    have hpos : 0 < μ (Units.val '' interior K) :=
      (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ isOpen_interior).measure_pos μ
        (hint.image _)
    exact (hpos.trans_le (measure_mono (Set.image_mono interior_subset))).ne'
  · rw [ev.comap_apply, withDensity_apply _ ((hK.image Units.continuous_val).measurableSet)]
    have hc : ContinuousOn (fun x : ℝ => |x|⁻¹) (Units.val '' K) := by
      apply ContinuousOn.inv₀ (by fun_prop)
      rintro x ⟨u, hu, rfl⟩
      exact (abs_pos.mpr u.ne_zero).ne'
    have hi := ContinuousOn.integrableOn_compact (μ := μ) (hK.image Units.continuous_val) hc
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x => by positivity))]
    exact ENNReal.ofReal_ne_top

private theorem realUnits_density_integral (f : ℝ → ℂ) :
    (∫ u : ℝˣ, f u.val ∂Measure.comap Units.val
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (|x|⁻¹)))) =
      ∫ x : ℝ, f x / ((|x| : ℝ) : ℂ) := by
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).measurableEmbedding
  rw [← ev.integral_map, ev.map_comap]
  have hrange : Set.range (Units.val : ℝˣ → ℝ) = {0}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩; exact u.ne_zero
    · intro hx; exact ⟨Units.mk0 x hx, rfl⟩
  rw [hrange]
  have hz : (volume.withDensity (fun x : ℝ => ENNReal.ofReal (|x|⁻¹))) {0} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  rw [Measure.restrict_eq_self_of_ae_mem]
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [Complex.real_smul, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ |x|⁻¹), div_eq_mul_inv, mul_comm]
  · simpa only [ae_iff, Set.mem_compl_iff, not_not, Set.setOf_mem_eq] using hz

theorem realUnits_haar_integral_density (ν : Measure ℝˣ) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℂ,
      (∫ u : ℝˣ, f u.val ∂ν) = c • (∫ x : ℝ, f x / ((|x| : ℝ) : ℂ)) := by
  letI : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
  let μ : Measure ℝˣ := Measure.comap Units.val
    (volume.withDensity (fun x : ℝ => ENNReal.ofReal (|x|⁻¹)))
  letI : μ.IsHaarMeasure := realUnits_density_isHaarMeasure volume
  refine ⟨(ν.haarScalarFactor μ : ℝ), ?_, ?_⟩
  · exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure ν μ
  · intro f
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul ν μ, integral_smul_nnreal_measure]
    congr 1
    exact realUnits_density_integral f

 local instance instBorelSpaceHaarDisintegrationComplexUnits : BorelSpace ℂˣ := ⟨by
  change MeasurableSpace.comap Units.val (borel ℂ) = borel ℂˣ
  rw [Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
private theorem complexUnits_density_integral (f : ℂ → ℂ) :
    (∫ u : ℂˣ, f u.val ∂Measure.comap Units.val
      (volume.withDensity (fun z : ℂ => ENNReal.ofReal ((Real.pi * ‖z‖ ^ 2)⁻¹)))) =
      (Real.pi : ℂ)⁻¹ * (∫ z : ℂ, f z / ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).measurableEmbedding
  rw [← ev.integral_map, ev.map_comap]
  have hrange : Set.range (Units.val : ℂˣ → ℂ) = {0}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩; exact u.ne_zero
    · intro hx; exact ⟨Units.mk0 x hx, rfl⟩
  rw [hrange]
  have hz : (volume.withDensity (fun z : ℂ => ENNReal.ofReal ((Real.pi * ‖z‖ ^ 2)⁻¹))) {0} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  rw [Measure.restrict_eq_self_of_ae_mem]
  · rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top), ← integral_const_mul]
    simp only [Complex.real_smul, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp [div_eq_mul_inv, mul_inv, mul_comm, mul_assoc, mul_left_comm]
  · simpa only [ae_iff, Set.mem_compl_iff, not_not, Set.setOf_mem_eq] using hz

theorem complexUnits_haar_integral_density (ν : Measure ℂˣ) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℂ → ℂ,
      (∫ u : ℂˣ, f u.val ∂ν) = c • (∫ z : ℂ, f z / ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  let μ : Measure ℂˣ := Measure.comap Units.val
    (volume.withDensity (fun z : ℂ => ENNReal.ofReal ((Real.pi * ‖z‖ ^ 2)⁻¹)))
  letI : μ.IsHaarMeasure := ProbeSheetFourierMellinBounds.complexUnits_density_isHaarMeasure volume
  refine ⟨(ν.haarScalarFactor μ : ℝ) / Real.pi, ?_, ?_⟩
  · exact div_pos (by exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure ν μ)
      Real.pi_pos
  · intro f
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul ν μ, integral_smul_nnreal_measure]
    rw [show (∫ u : ℂˣ, f u.val ∂μ) = _ from complexUnits_density_integral f]
    simp [NNReal.smul_def, Complex.real_smul, smul_eq_mul, div_eq_mul_inv, mul_assoc]
 def rawProdUnits (M N : Type*) [Monoid M] [Monoid N]
    [TopologicalSpace M] [TopologicalSpace N] : (M × N)ˣ ≃ₜ* Mˣ × Nˣ where
  __ := MulEquiv.prodUnits
  continuous_toFun := Homeomorph.prodUnits.continuous
  continuous_invFun := Homeomorph.prodUnits.symm.continuous
 def rawProdCongr {M N P Q : Type*} [Monoid M] [Monoid N] [Monoid P] [Monoid Q]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    (e : M ≃ₜ* N) (f : P ≃ₜ* Q) : M × P ≃ₜ* N × Q where
  __ := e.toMulEquiv.prodCongr f.toMulEquiv
  continuous_toFun := e.continuous.prodMap f.continuous
  continuous_invFun := e.symm.continuous.prodMap f.symm.continuous
 def rawSplitAt {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, Monoid (M i)] [∀ i, TopologicalSpace (M i)] (i : ι) :
    ((j : ι) → M j) ≃ₜ* M i × ((j : {j : ι // j ≠ i}) → M j) where
  toEquiv := Equiv.piSplitAt i M
  map_mul' := by intro x y; rfl
  continuous_toFun := (Homeomorph.piSplitAt i M).continuous
  continuous_invFun := (Homeomorph.piSplitAt i M).symm.continuous
 def rawAssoc (M N P : Type*) [Monoid M] [Monoid N] [Monoid P]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] :
    (M × N) × P ≃ₜ* M × (N × P) where
  toEquiv := Equiv.prodAssoc M N P
  map_mul' := by intro x y; rfl
  continuous_toFun := (Homeomorph.prodAssoc M N P).continuous
  continuous_invFun := (Homeomorph.prodAssoc M N P).symm.continuous

def rawCompletionIsolation {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F) :
    (SLocalProduct F S)ˣ ≃ₜ* v.Completionˣ × RemainingCoordinates S v :=
  ((rawProdUnits _ _).trans
    (rawProdCongr ContinuousMulEquiv.piUnits ContinuousMulEquiv.piUnits)).trans
      ((rawProdCongr (rawSplitAt (fun w : InfinitePlace F => w.Completionˣ) v)
        (ContinuousMulEquiv.refl _)).trans (rawAssoc _ _ _))
@[simp] theorem rawCompletionIsolation_fst {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (y : (SLocalProduct F S)ˣ) :
    ((rawCompletionIsolation S v y).1).val = y.val.1 v := rfl
@[simp] theorem rawCompletionIsolation_remaining_arch {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (y : (SLocalProduct F S)ˣ) (w : {w : InfinitePlace F // w ≠ v}) :
    (((rawCompletionIsolation S v y).2).1 w).val = y.val.1 w := rfl
@[simp] theorem rawCompletionIsolation_remaining_finite {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (y : (SLocalProduct F S)ˣ) (w : S) :
    (((rawCompletionIsolation S v y).2).2 w).val = y.val.2 w := rfl

def remainingModulus {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (p : RemainingCoordinates S v) : ℝ :=
  (∏ w : {w : InfinitePlace F // w ≠ v}, ‖(p.1 w).val‖ ^ 2) *
    ∏ w : S, ‖(p.2 w).val‖

theorem remainingModulus_pos {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (p : RemainingCoordinates S v) : 0 < remainingModulus S v p := by
  apply mul_pos
  · exact Finset.prod_pos fun w _ => pow_pos (Units.norm_pos (p.1 w)) _
  · exact Finset.prod_pos fun w _ => Units.norm_pos (p.2 w)

theorem remainingModulus_continuous {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F) :
    Continuous (remainingModulus S v) := by
  unfold remainingModulus
  fun_prop

theorem remainingLogModulus_measurable {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F) :
    Measurable (fun p => Real.log (remainingModulus S v p)) := by
  letI : BorelSpace (RemainingCoordinates S v) := ⟨rfl⟩
  exact Real.measurable_log.comp (remainingModulus_continuous S v).measurable

theorem rawCompletionIsolation_modulus {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (y : (SLocalProduct F S)ˣ) :
    ProbeWeight.modulus F S y = ‖y.val.1 v‖ ^ 2 *
      remainingModulus S v (rawCompletionIsolation S v y).2 := by
  unfold ProbeWeight.modulus remainingModulus
  simp only [rawCompletionIsolation_remaining_arch, rawCompletionIsolation_remaining_finite]
  rw [Fintype.prod_eq_mul_prod_compl v]
  have he : (∏ w ∈ ({v}ᶜ : Finset (InfinitePlace F)), ‖y.val.1 w‖ ^ 2) =
      ∏ w : {w : InfinitePlace F // w ≠ v}, ‖y.val.1 w‖ ^ 2 := by
    exact Finset.prod_subtype _ (by simp) _
  rw [he]
  ring

theorem rawCompletionIsolation_log_modulus {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (y : (SLocalProduct F S)ˣ) :
    Real.log (ProbeWeight.modulus F S y) = Real.log (‖y.val.1 v‖ ^ 2) +
      Real.log (remainingModulus S v (rawCompletionIsolation S v y).2) := by
  rw [rawCompletionIsolation_modulus, Real.log_mul]
  · exact pow_ne_zero _ (Units.norm_pos (rawCompletionIsolation S v y).1).ne'
  · exact (remainingModulus_pos S v _).ne'

theorem isolate_integral_of_scaled_product
    {G X Y : Type*} [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure G) (μ : Measure X) (η : Measure Y) [SFinite μ] [SFinite η]
    (e : G ≃ᵐ X × Y) (c : NNReal)
    (he : MeasurePreserving e ν (c • (μ.prod η)))
    (f : G → ℂ) (b : X → ℂ) (a : Y → ℂ)
    (hb : Integrable b μ) (ha : Integrable a η)
    (L : G → ℝ) (LX : X → ℝ) (LY : Y → ℝ)
    (hLX : Measurable LX) (hLY : Measurable LY)
    (hf : ∀ y, f y = b (e y).1 * a (e y).2)
    (hL : ∀ y, L y = LX (e y).1 + LY (e y).2)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (hbound : ∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) :
    (∫ y, f y * φ (L y) ∂ν) =
      ∫ p, ((c : ℂ) * a p) * (∫ x, b x * φ (LX x + LY p) ∂μ) ∂η := by
  obtain ⟨C, hC⟩ := hbound
  have hprod : Integrable
      (fun p : X × Y => (b p.1 * a p.2) * φ (LX p.1 + LY p.2)) (μ.prod η) :=
    (hb.mul_prod ha).mul_bdd
      (hφ.measurable.comp ((hLX.comp measurable_fst).add
        (hLY.comp measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC _)
  calc
    _ = ∫ y, (b (e y).1 * a (e y).2) * φ (LX (e y).1 + LY (e y).2) ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      rw [hf, hL]
    _ = ∫ p : X × Y, (b p.1 * a p.2) * φ (LX p.1 + LY p.2) ∂(c • (μ.prod η)) :=
      he.integral_comp e.measurableEmbedding
        (fun p : X × Y => (b p.1 * a p.2) * φ (LX p.1 + LY p.2))
    _ = (c : ℂ) * ∫ p : X × Y, (b p.1 * a p.2) * φ (LX p.1 + LY p.2) ∂μ.prod η := by
      rw [integral_smul_nnreal_measure]
      simp only [NNReal.smul_def, Complex.real_smul]
    _ = (c : ℂ) * ∫ p, a p * (∫ x, b x * φ (LX x + LY p) ∂μ) ∂η := by
      congr 1
      rw [integral_prod _ hprod, integral_integral_swap hprod]
      apply integral_congr_ae
      filter_upwards with p
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      ring

private lemma fieldUnitsBorel {K : Type*} [Field K] [TopologicalSpace K]
    [ContinuousInv₀ K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K), Units.isEmbedding_val₀.isInducing.eq_induced,
    borel_comap]⟩
def realCompletionUnitEquiv {F : Type} [Field F] [NumberField F]
    (v : InfinitePlace F) (hv : v.IsReal) : v.Completionˣ ≃ₜ* ℝˣ :=
  Units.mapContinuousMulEquiv {
    toMulEquiv := (InfinitePlace.Completion.ringEquivRealOfIsReal hv).toMulEquiv
    continuous_toFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).continuous
    continuous_invFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous }
def complexCompletionUnitEquiv {F : Type} [Field F] [NumberField F]
    (v : InfinitePlace F) (hv : v.IsComplex) : v.Completionˣ ≃ₜ* ℂˣ :=
  Units.mapContinuousMulEquiv {
    toMulEquiv := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMulEquiv
    continuous_toFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous
    continuous_invFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.continuous }

local instance {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : MeasurableSpace (SLocalProduct F S) := borel _
private lemma rawUnitsBorel {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    @BorelSpace (SLocalProduct F S)ˣ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) := by
  have he : Topology.IsEmbedding (Units.val : (SLocalProduct F S)ˣ → SLocalProduct F S) := by
    let e0 := (rawProdUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)).trans
      (rawProdCongr ContinuousMulEquiv.piUnits ContinuousMulEquiv.piUnits)
    have hi := ((Topology.IsEmbedding.piMap (fun v : InfinitePlace F =>
      (Units.isEmbedding_val₀ (G₀ := v.Completion)))).prodMap
      (Topology.IsEmbedding.piMap (fun v : S =>
        (Units.isEmbedding_val₀ (G₀ := v.val.adicCompletion F)))))
    exact hi.comp e0.toHomeomorph.isEmbedding
  exact ⟨by
    change MeasurableSpace.comap Units.val (borel (SLocalProduct F S)) = borel _
    rw [he.isInducing.eq_induced, borel_comap]⟩

theorem rawCompletionIsolation_haar {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v : InfinitePlace F)
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (μ : Measure v.Completionˣ) (hμ : μ.IsHaarMeasure)
    (η : Measure (RemainingCoordinates S v)) (hη : η.IsHaarMeasure) :
    ∃ c : NNReal, ν.map (rawCompletionIsolation S v) = c • μ.prod η := by
  letI : BorelSpace (RemainingCoordinates S v) := ⟨rfl⟩
  letI : BorelSpace v.Completionˣ := fieldUnitsBorel
  letI : MeasurableSpace (SLocalProduct F S) := borel _
  letI : BorelSpace (SLocalProduct F S)ˣ := rawUnitsBorel S
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (w : S) : TopologicalSpace.SeparableSpace (w.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (w.val.denseRange_algebraMap F)
  letI (w : S) : SecondCountableTopology (w.val.adicCompletion F) := inferInstance
  letI (w : S) : SecondCountableTopology (w.val.adicCompletion F)ˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completion := by
    rcases w.isReal_or_isComplex with hw | hw
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).toHomeomorph.secondCountableTopology
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).toHomeomorph.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  letI (w : InfinitePlace F) : BorelSpace w.Completionˣ := fieldUnitsBorel
  letI (w : S) : BorelSpace (w.val.adicCompletion F)ˣ := fieldUnitsBorel
  letI := hν
  letI := hμ
  letI := hη
  have hsfμ : SFinite μ := inferInstance
  have hsfη : SFinite η := inferInstance
  have hmulμ : MeasurableMul v.Completionˣ := inferInstance
  have hmulη : MeasurableMul (RemainingCoordinates S v) := inferInstance
  let e := rawCompletionIsolation S v
  let ν' := ν.map e
  letI : ν'.IsHaarMeasure := e.isHaarMeasure_map ν
  exact ⟨ν'.haarScalarFactor (μ.prod η), Measure.isMulLeftInvariant_eq_smul ν' (μ.prod η)⟩

def completionTensorFactor {F : Type} [Field F] [NumberField F]
    (gR : {v : InfinitePlace F // v.IsReal} → SchwartzMap ℝ ℂ)
    (gC : {v : InfinitePlace F // v.IsComplex} → SchwartzMap ℂ ℂ)
    (v : InfinitePlace F) (x : v.Completion) : ℂ :=
  if hv : v.IsReal then gR ⟨v, hv⟩ (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x)
  else gC ⟨v, v.not_isReal_iff_isComplex.mp hv⟩ (InfinitePlace.Completion.extensionEmbedding v x)

@[simp] theorem completionTensorFactor_real {F : Type} [Field F] [NumberField F]
    (gR : {v : InfinitePlace F // v.IsReal} → SchwartzMap ℝ ℂ)
    (gC : {v : InfinitePlace F // v.IsComplex} → SchwartzMap ℂ ℂ)
    (v : InfinitePlace F) (hv : v.IsReal) (x : v.Completion) :
    completionTensorFactor gR gC v x =
      gR ⟨v, hv⟩ (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x) := by
  simp [completionTensorFactor, hv]

@[simp] theorem completionTensorFactor_complex {F : Type} [Field F] [NumberField F]
    (gR : {v : InfinitePlace F // v.IsReal} → SchwartzMap ℝ ℂ)
    (gC : {v : InfinitePlace F // v.IsComplex} → SchwartzMap ℂ ℂ)
    (v : InfinitePlace F) (hv : v.IsComplex) (x : v.Completion) :
    completionTensorFactor gR gC v x =
      gC ⟨v, hv⟩ (InfinitePlace.Completion.extensionEmbedding v x) := by
  simp [completionTensorFactor, v.not_isReal_iff_isComplex.mpr hv]

set_option maxHeartbeats 1000000

attribute [local instance] fieldUnitsBorel

 local instance instSecondCountableTopologyLocalSheetCompletion {F : Type} [Field F] [NumberField F]
    (w : InfinitePlace F) : SecondCountableTopology w.Completion := by
  rcases w.isReal_or_isComplex with hw | hw
  · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).toHomeomorph.secondCountableTopology
  · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).toHomeomorph.secondCountableTopology

 local instance instSecondCountableTopologyLocalSheetCompletionUnits {F : Type} [Field F] [NumberField F]
    (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

 def realC {F : Type} [Field F] [NumberField F]
    {v : InfinitePlace F} (hv : v.IsReal) : v.Completion ≃ₜ* ℝ where
  __ := (InfinitePlace.Completion.ringEquivRealOfIsReal hv).toMulEquiv
  continuous_toFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).continuous
  continuous_invFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous

 def complexC {F : Type} [Field F] [NumberField F]
    {v : InfinitePlace F} (hv : v.IsComplex) : v.Completion ≃ₜ* ℂ where
  __ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMulEquiv
  continuous_toFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous
  continuous_invFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.continuous

 def archTest {F : Type} [Field F] [NumberField F]
    (gR : (v : {v : InfinitePlace F // v.IsReal}) → SchwartzMap ℝ ℂ)
    (gC : (v : {v : InfinitePlace F // v.IsComplex}) → SchwartzMap ℂ ℂ)
    (v : InfinitePlace F) (x : v.Completion) : ℂ :=
  if hv : v.IsReal then gR ⟨v, hv⟩ (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x)
  else gC ⟨v, InfinitePlace.not_isReal_iff_isComplex.mp hv⟩
    (InfinitePlace.Completion.extensionEmbedding v x)

private lemma archTest_prod {F : Type} [Field F] [NumberField F]
    (gR : (v : {v : InfinitePlace F // v.IsReal}) → SchwartzMap ℝ ℂ)
    (gC : (v : {v : InfinitePlace F // v.IsComplex}) → SchwartzMap ℂ ℂ)
    (x : InfiniteAdeleRing F) :
    (∏ v, archTest gR gC v (x v)) =
      (∏ v, gR v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x).1 v)) *
      ∏ v, gC v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 v) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace F => v.IsReal)]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    simp [archTest, v.prop]
  · apply Fintype.prod_equiv
      (Equiv.subtypeEquivRight (fun _ => InfinitePlace.not_isReal_iff_isComplex))
    intro v
    simp only [archTest, dif_neg v.prop]
    rfl

private lemma archTest_integrable {F : Type} [Field F] [NumberField F]
    (gR : (v : {v : InfinitePlace F // v.IsReal}) → SchwartzMap ℝ ℂ)
    (gC : (v : {v : InfinitePlace F // v.IsComplex}) → SchwartzMap ℂ ℂ)
    (v : InfinitePlace F) (μ : Measure v.Completionˣ) [μ.IsHaarMeasure]
    (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun x : v.Completionˣ => archTest gR gC v x.val *
      ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) μ := by
  rcases v.isReal_or_isComplex with hv | hv
  · let e := Units.mapContinuousMulEquiv (realC hv)
    letI : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
    letI : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
    have hi := ProbeSheetGlobalIntegrability.schwartz_realUnitsMellin_integrable
      (gR ⟨v, hv⟩) (μ.map e) (σ : ℂ) hσ
    have hn (x : v.Completion) :
        ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x‖ = ‖x‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero
        (map_zero _) x
    have hi' := e.toHomeomorph.measurableEmbedding.integrable_map_iff.mp hi
    change Integrable (fun x : v.Completionˣ =>
      gR ⟨v, hv⟩ (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x.val) *
      ((‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x.val‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) μ at hi'
    simpa only [archTest, dif_pos hv, hn] using hi'
  · let e := Units.mapContinuousMulEquiv (complexC hv)
    letI : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
    letI : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
    have hi := ProbeSheetFourierMellinBounds.schwartz_complexUnitsMellin_integrable_of_isHaarMeasure
      (gC ⟨v, hv⟩) (μ.map e) (σ : ℂ) hσ
    have hn (x : v.Completion) :
        ‖InfinitePlace.Completion.extensionEmbedding v x‖ = ‖x‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
        (map_zero _) x
    have hi' := e.toHomeomorph.measurableEmbedding.integrable_map_iff.mp hi
    change Integrable (fun x : v.Completionˣ =>
      gC ⟨v, hv⟩ (InfinitePlace.Completion.extensionEmbedding v x.val) *
      ((‖InfinitePlace.Completion.extensionEmbedding v x.val‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) μ at hi'
    simpa only [archTest, dif_neg (InfinitePlace.not_isReal_iff_isComplex.mpr hv), hn] using hi'

private lemma cpow_prod_nonneg {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (z : ℂ) :
    ((∏ i ∈ s, b i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (b i : ℂ) ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hb i (by simp))
        (Finset.prod_nonneg (fun j hj => hb j (by simp [hj]))),
      ih (fun j hj => hb j (by simp [hj])), Finset.prod_insert hi]

private lemma cast_integrable {X : Type*} {m n : MeasurableSpace X}
    (h : m = n) (μ : @Measure X m) (f : X → ℂ)
    (hf : @Integrable ℂ _ _ X m f μ) :
    @Integrable ℂ _ _ X n f (Eq.mp (congrArg (fun m => @Measure X m) h) μ) := by
  subst n
  exact hf

private lemma cast_haar {X : Type*} [Group X] [TopologicalSpace X]
    {m n : MeasurableSpace X} (h : m = n) (μ : @Measure X m)
    (hh : @Measure.IsHaarMeasure X _ _ m μ) :
    @Measure.IsHaarMeasure X _ _ n (Eq.mp (congrArg (fun m => @Measure X m) h) μ) := by
  subst n
  exact hh

theorem schwartzTensor_isolate_archimedean_integral
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ (v : InfinitePlace F) (η : Measure (RemainingCoordinates S v))
      (_ : SFinite η) (L : RemainingCoordinates S v → ℝ)
      (a : RemainingCoordinates S v → ℂ),
      Measurable L ∧ Integrable a η ∧
      ((∃ g : SchwartzMap ℝ ℂ, v.IsReal ∧
        ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
          (∫ y : (SLocalProduct F S)ˣ,
            (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
              φ (Real.log (ProbeWeight.modulus F S y)) ∂ν) =
            ∫ p, a p * (∫ x : ℝ,
              (g x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) / ((|x| : ℝ) : ℂ)) *
                φ (Real.log (x ^ 2) + L p)) ∂η) ∨
       (∃ g : SchwartzMap ℂ ℂ, v.IsComplex ∧
        ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
          (∫ y : (SLocalProduct F S)ˣ,
            (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
              φ (Real.log (ProbeWeight.modulus F S y)) ∂ν) =
            ∫ p, a p * (∫ z : ℂ,
              (g z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) /
                ((‖z‖ ^ 2 : ℝ) : ℂ)) *
                φ (Real.log (‖z‖ ^ 2) + L p)) ∂η)) := by
  classical
  obtain ⟨ct, gR, gC, gF, hF, ht⟩ := hh
  let v : InfinitePlace F := Classical.choice inferInstance
  letI : BorelSpace (RemainingCoordinates S v) := ⟨rfl⟩
  letI : BorelSpace (SLocalProduct F S)ˣ := rawUnitsBorel S
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (w : S) : TopologicalSpace.SeparableSpace (w.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (w.val.denseRange_algebraMap F)
  letI (w : S) : SecondCountableTopology (w.val.adicCompletion F) := inferInstance
  letI (w : S) : SecondCountableTopology (w.val.adicCompletion F)ˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  letI (w : S) : MeasurableSpace (w.val.adicCompletion F) := borel _
  letI (w : S) : BorelSpace (w.val.adicCompletion F) := ⟨rfl⟩
  let μ : Measure v.Completionˣ := Measure.haar
  let ηA : Measure ((w : {w : InfinitePlace F // w ≠ v}) → w.val.Completionˣ) :=
    Measure.pi (fun _ => Measure.haar)
  let ηF : Measure ((w : S) → (w.val.adicCompletion F)ˣ) :=
    Measure.pi (fun _ => Measure.haar)
  have hm : (@Prod.instMeasurableSpace
      ((w : {w : InfinitePlace F // w ≠ v}) → w.val.Completionˣ)
      ((w : S) → (w.val.adicCompletion F)ˣ) _ _) = borel (RemainingCoordinates S v) :=
    @BorelSpace.measurable_eq
      (((w : {w : InfinitePlace F // w ≠ v}) → w.val.Completionˣ) ×
       ((w : S) → (w.val.adicCompletion F)ˣ)) _ (@Prod.instMeasurableSpace _ _ _ _)
      (by infer_instance)
  let η : Measure (RemainingCoordinates S v) :=
    Eq.mp (congrArg (fun m => @Measure (RemainingCoordinates S v) m) hm) (ηA.prod ηF)
  letI : μ.IsHaarMeasure := inferInstanceAs (Measure.haar.IsHaarMeasure)
  letI : η.IsHaarMeasure := cast_haar hm (ηA.prod ηF) (by dsimp [ηA, ηF]; infer_instance)
  letI : SFinite η := inferInstance
  let kA (w : InfinitePlace F) (x : w.Completionˣ) :=
    archTest gR gC w x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)
  let kF (w : S) (x : (w.val.adicCompletion F)ˣ) :=
    gF w x.val * (‖x.val‖ : ℂ) ^ (σ : ℂ)
  let b : v.Completionˣ → ℂ := kA v
  let a0 : RemainingCoordinates S v → ℂ := fun p =>
    ct * ((∏ w : {w : InfinitePlace F // w ≠ v}, kA w (p.1 w)) *
      ∏ w : S, kF w (p.2 w))
  have hb : Integrable b μ := archTest_integrable gR gC v μ σ hσ
  have haA : Integrable (fun p => ∏ w : {w : InfinitePlace F // w ≠ v}, kA w (p w)) ηA :=
    Integrable.fintype_prod_dep (fun w =>
      archTest_integrable gR gC w.val Measure.haar σ hσ)
  have haF : Integrable (fun p => ∏ w : S, kF w (p w)) ηF :=
    Integrable.fintype_prod_dep (fun w =>
      ProbeSheetGlobalIntegrability.finiteUnitsMellin_integrable F w.val
        (gF w) (hF w).1 (hF w).2 Measure.haar (σ : ℂ) hσ)
  have ha : Integrable a0 η :=
    cast_integrable hm (ηA.prod ηF) a0 ((haA.mul_prod haF).const_mul ct)
  obtain ⟨c, hc⟩ := rawCompletionIsolation_haar S v ν hν μ inferInstance η inferInstance
  let e := (rawCompletionIsolation S v).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e ν (c • μ.prod η) := ⟨e.measurable, hc⟩
  let L : RemainingCoordinates S v → ℝ := fun p => Real.log (remainingModulus S v p)
  let LX : v.Completionˣ → ℝ := fun x => Real.log (‖x.val‖ ^ 2)
  have hL : Measurable L := remainingLogModulus_measurable S v
  have hLX : Measurable LX := by dsimp [LX]; fun_prop
  have hf (y : (SLocalProduct F S)ˣ) :
      h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ) =
        b (e y).1 * a0 (e y).2 := by
    have ht' : h y.val = ct *
        ((∏ w : InfinitePlace F, archTest gR gC w (y.val.1 w)) *
          ∏ w : S, gF w (y.val.2 w)) := by
      rw [archTest_prod]; exact ht _
    rw [ht', rawCompletionIsolation_modulus S v,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (sq_nonneg _)
        (remainingModulus_pos S v _).le]
    dsimp [b, a0, kA, kF, e]
    simp only [rawCompletionIsolation_fst, rawCompletionIsolation_remaining_arch,
      rawCompletionIsolation_remaining_finite, Finset.prod_mul_distrib]
    rw [Fintype.prod_eq_mul_prod_compl v]
    have hp : (∏ w ∈ ({v}ᶜ : Finset (InfinitePlace F)), archTest gR gC w (y.val.1 w)) =
        ∏ w : {w : InfinitePlace F // w ≠ v}, archTest gR gC w (y.val.1 w) :=
      Finset.prod_subtype _ (by simp) _
    rw [hp]
    unfold remainingModulus
    simp only [rawCompletionIsolation_remaining_arch, rawCompletionIsolation_remaining_finite]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)),
      cpow_prod_nonneg _ _ (fun _ _ => sq_nonneg _) (σ : ℂ),
      cpow_prod_nonneg _ _ (fun _ _ => norm_nonneg _) (σ : ℂ)]
    change _ = (archTest gR gC v (y.val.1 v) * ((‖y.val.1 v‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) *
      (ct * ((∏ w : {w : InfinitePlace F // w ≠ v}, archTest gR gC w (y.val.1 w)) *
        (∏ w : {w : InfinitePlace F // w ≠ v}, ((‖y.val.1 w‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) *
        ((∏ w : S, gF w (y.val.2 w)) * ∏ w : S, (‖y.val.2 w‖ : ℂ) ^ (σ : ℂ))))
    simp only [Finset.univ_eq_attach]
    ring
  have hiso (φ : ℝ → ℂ) (hφ : Continuous φ) (hbound : ∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) :=
    isolate_integral_of_scaled_product ν μ η e c he
      (fun y => h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) b a0 hb ha
      (fun y => Real.log (ProbeWeight.modulus F S y)) LX L hLX hL hf
      (fun y => rawCompletionIsolation_log_modulus S v y) φ hφ hbound
  rcases v.isReal_or_isComplex with hv | hv
  · let u := Units.mapContinuousMulEquiv (realC hv)
    let ρ : Measure ℝˣ := μ.map u
    letI : ρ.IsHaarMeasure := u.isHaarMeasure_map μ
    obtain ⟨d, hd, hden⟩ := realUnits_haar_integral_density ρ
    let a : RemainingCoordinates S v → ℂ := fun p =>
      (c : ℂ) * (d : ℂ) * a0 p
    refine ⟨v, η, inferInstance, L, a, hL, ha.const_mul _, Or.inl ?_⟩
    refine ⟨gR ⟨v, hv⟩, hv, ?_⟩
    intro φ hφ hbound
    rw [hiso φ hφ hbound]
    apply integral_congr_ae
    filter_upwards with p
    have hn (x : v.Completion) :
        ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x‖ = ‖x‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero
        (map_zero _) x
    let f : ℝ → ℂ := fun x =>
      (gR ⟨v, hv⟩ x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) *
        φ (Real.log (x ^ 2) + L p)
    have hcomp (x : v.Completionˣ) :
        b x * φ (LX x + L p) = f (u x).val := by
      change _ = f (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x.val)
      dsimp [b, kA, archTest, LX, f]
      rw [dif_pos hv]
      have hs : (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x.val) ^ 2 =
          ‖x.val‖ ^ 2 := by
        rw [← hn x.val, Real.norm_eq_abs, sq_abs]
      rw [hs]
    have hi : (∫ x, b x * φ (LX x + L p) ∂μ) =
        (d : ℂ) * (∫ x : ℝ,
          ((gR ⟨v, hv⟩ x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) / ((|x| : ℝ) : ℂ)) *
            φ (Real.log (x ^ 2) + L p)) := by
      calc
        _ = ∫ x, f (u x).val ∂μ := integral_congr_ae (Filter.Eventually.of_forall hcomp)
        _ = ∫ x : ℝˣ, f x.val ∂ρ :=
          (u.toHomeomorph.measurableEmbedding.integral_map (fun x : ℝˣ => f x.val)).symm
        _ = _ := by
          rw [hden f]
          simp only [Complex.real_smul]
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          dsimp [f]
          ring
    rw [hi]
    dsimp [a]
    ring
  · let u := Units.mapContinuousMulEquiv (complexC hv)
    let ρ : Measure ℂˣ := μ.map u
    letI : ρ.IsHaarMeasure := u.isHaarMeasure_map μ
    obtain ⟨d, hd, hden⟩ := complexUnits_haar_integral_density ρ
    let a : RemainingCoordinates S v → ℂ := fun p =>
      (c : ℂ) * (d : ℂ) * a0 p
    refine ⟨v, η, inferInstance, L, a, hL, ha.const_mul _, Or.inr ?_⟩
    refine ⟨gC ⟨v, hv⟩, hv, ?_⟩
    intro φ hφ hbound
    rw [hiso φ hφ hbound]
    apply integral_congr_ae
    filter_upwards with p
    have hn (x : v.Completion) :
        ‖InfinitePlace.Completion.extensionEmbedding v x‖ = ‖x‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
        (map_zero _) x
    let f : ℂ → ℂ := fun x =>
      (gC ⟨v, hv⟩ x * ((‖x‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) *
        φ (Real.log (‖x‖ ^ 2) + L p)
    have hcomp (x : v.Completionˣ) :
        b x * φ (LX x + L p) = f (u x).val := by
      change _ = f (InfinitePlace.Completion.extensionEmbedding v x.val)
      dsimp [b, kA, archTest, LX, f]
      rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.mpr hv), hn]
    have hi : (∫ x, b x * φ (LX x + L p) ∂μ) =
        (d : ℂ) * (∫ x : ℂ,
          ((gC ⟨v, hv⟩ x * ((‖x‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) / ((‖x‖ ^ 2 : ℝ) : ℂ)) *
            φ (Real.log (‖x‖ ^ 2) + L p)) := by
      calc
        _ = ∫ x, f (u x).val ∂μ := integral_congr_ae (Filter.Eventually.of_forall hcomp)
        _ = ∫ x : ℂˣ, f x.val ∂ρ :=
          (u.toHomeomorph.measurableEmbedding.integral_map (fun x : ℂˣ => f x.val)).symm
        _ = _ := by
          rw [hden f]
          simp only [Complex.real_smul]
          congr 1
          apply integral_congr_ae
          filter_upwards with x
          dsimp [f]
          ring
    rw [hi]
    dsimp [a]
    ring

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.RadialIsolation

end
