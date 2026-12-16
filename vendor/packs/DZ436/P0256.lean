-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0246
public import DZ436.P0253
public import DZ436.P0245
public import DZ436.P0252
public import DZ436.P0254
public import DZ436.P0251

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.CompactRootCharacterAverages
section








noncomputable section

namespace DedekindZetaZeroFree.KPRootAverage

section AdditiveRoot

variable {K V : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [AddCommGroup V] [Module ℂ V]

abbrev LevelQuotient (L J : AddSubgroup K) := L ⧸ J.addSubgroupOf L

theorem finite_levelQuotient (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K)) :
    Finite (LevelQuotient L J) := by
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hLcompact
  exact (J.addSubgroupOf L).quotient_finite_of_isOpen
    (hJopen.preimage continuous_subtype_val)

def representative (L J : AddSubgroup K) (q : LevelQuotient L J) : L :=
  Quotient.out q

theorem representative_mk (L J : AddSubgroup K) (q : LevelQuotient L J) :
    QuotientAddGroup.mk' (J.addSubgroupOf L) (representative L J q) = q := by
  exact Quotient.out_eq q

theorem fixedSubmodule_stable (ρ : Representation ℂ (Multiplicative K) V)
    (J : AddSubgroup K) (t : Multiplicative K) :
    fixedSubmodule ρ J.toSubgroup ≤ (fixedSubmodule ρ J.toSubgroup).comap (ρ t) := by
  intro v hv j
  change ρ (j : Multiplicative K) (ρ t v) = ρ t v
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
    hv j]

def fixedRepresentation (ρ : Representation ℂ (Multiplicative K) V)
    (J : AddSubgroup K) :
    Representation ℂ (Multiplicative K) (fixedSubmodule ρ J.toSubgroup) :=
  ρ.subrepresentation (fixedSubmodule ρ J.toSubgroup) (fixedSubmodule_stable ρ J)

theorem fixedRepresentation_eq (ρ : Representation ℂ (Multiplicative K) V)
    (L J : AddSubgroup K) {a b : L}
    (h : QuotientAddGroup.mk' (J.addSubgroupOf L) a =
      QuotientAddGroup.mk' (J.addSubgroupOf L) b) :
    fixedRepresentation ρ J (Multiplicative.ofAdd (a : K)) =
      fixedRepresentation ρ J (Multiplicative.ofAdd (b : K)) := by
  have hab' : a - b ∈ J.addSubgroupOf L := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hab : (a : K) - (b : K) ∈ J := hab'
  ext v
  change ρ (Multiplicative.ofAdd (a : K)) (v : V) =
    ρ (Multiplicative.ofAdd (b : K)) (v : V)
  have hv := v.property ⟨Multiplicative.ofAdd ((a : K) - (b : K)), hab⟩
  have heq : Multiplicative.ofAdd (a : K) =
      Multiplicative.ofAdd (b : K) * Multiplicative.ofAdd ((a : K) - (b : K)) := by
    change (a : K) = (b : K) + ((a : K) - (b : K))
    abel
  rw [heq, map_mul, Module.End.mul_apply, hv]

def quotientRepresentation (ρ : Representation ℂ (Multiplicative K) V)
    (L J : AddSubgroup K) :
    Representation ℂ (Multiplicative (LevelQuotient L J))
      (fixedSubmodule ρ J.toSubgroup) where
  toFun q := fixedRepresentation ρ J
    (Multiplicative.ofAdd (representative L J (Multiplicative.toAdd q) : K))
  map_one' := by
    have h : QuotientAddGroup.mk' (J.addSubgroupOf L) (representative L J 0) =
        QuotientAddGroup.mk' (J.addSubgroupOf L) 0 := by
      rw [representative_mk]; rfl
    simpa using fixedRepresentation_eq ρ L J h
  map_mul' := by
    intro a b
    have h : QuotientAddGroup.mk' (J.addSubgroupOf L)
        (representative L J (Multiplicative.toAdd (a * b))) =
        QuotientAddGroup.mk' (J.addSubgroupOf L)
          (representative L J (Multiplicative.toAdd a) +
            representative L J (Multiplicative.toAdd b)) := by
      rw [representative_mk, map_add, representative_mk, representative_mk]
      rfl
    simpa [map_mul] using fixedRepresentation_eq ρ L J h

omit [TopologicalSpace K] [IsTopologicalAddGroup K] in
theorem character_eq (ψ : Multiplicative K →* ℂˣ)
    (L J : AddSubgroup K) (hψJ : ∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1)
    {a b : L} (h : QuotientAddGroup.mk' (J.addSubgroupOf L) a =
      QuotientAddGroup.mk' (J.addSubgroupOf L) b) :
    ψ (Multiplicative.ofAdd (a : K)) = ψ (Multiplicative.ofAdd (b : K)) := by
  have hab' : a - b ∈ J.addSubgroupOf L := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hab : (a : K) - (b : K) ∈ J := hab'
  have heq : Multiplicative.ofAdd (a : K) =
      Multiplicative.ofAdd (b : K) * Multiplicative.ofAdd ((a : K) - (b : K)) := by
    change (a : K) = (b : K) + ((a : K) - (b : K))
    abel
  rw [heq, map_mul, hψJ _ hab, mul_one]

def quotientCharacter (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K)
    (hψJ : ∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1) :
    Multiplicative (LevelQuotient L J) →* ℂˣ where
  toFun q := ψ (Multiplicative.ofAdd
    (representative L J (Multiplicative.toAdd q) : K))
  map_one' := by
    have h : QuotientAddGroup.mk' (J.addSubgroupOf L) (representative L J 0) =
        QuotientAddGroup.mk' (J.addSubgroupOf L) 0 := by
      simp [representative, QuotientAddGroup.mk'_apply, Quotient.out_eq]
    simpa using character_eq ψ L J hψJ h
  map_mul' := by
    intro a b
    have h : QuotientAddGroup.mk' (J.addSubgroupOf L)
        (representative L J (Multiplicative.toAdd (a * b))) =
        QuotientAddGroup.mk' (J.addSubgroupOf L)
          (representative L J (Multiplicative.toAdd a) +
            representative L J (Multiplicative.toAdd b)) := by
      simp only [map_add, representative, QuotientAddGroup.mk'_apply, Quotient.out_eq]
      rfl
    simpa [map_mul] using character_eq ψ L J hψJ h

theorem quotientCharacter_mk (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K)
    (hψJ : ∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1) (t : L) :
    quotientCharacter ψ L J hψJ
        (Multiplicative.ofAdd (QuotientAddGroup.mk' (J.addSubgroupOf L) t)) =
      ψ (Multiplicative.ofAdd (t : K)) := by
  exact character_eq ψ L J hψJ (representative_mk L J _)

end AdditiveRoot

end DedekindZetaZeroFree.KPRootAverage

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPRootAverage

section AdditiveRoot

variable {K V : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [AddCommGroup V] [Module ℂ V]

theorem quotientRepresentation_mk (ρ : Representation ℂ (Multiplicative K) V)
    (L J : AddSubgroup K) (t : L) (v : fixedSubmodule ρ J.toSubgroup) :
    quotientRepresentation ρ L J
        (Multiplicative.ofAdd (QuotientAddGroup.mk' (J.addSubgroupOf L) t)) v =
      fixedRepresentation ρ J (Multiplicative.ofAdd (t : K)) v := by
  have h : QuotientAddGroup.mk' (J.addSubgroupOf L)
      (representative L J (QuotientAddGroup.mk' (J.addSubgroupOf L) t)) =
      QuotientAddGroup.mk' (J.addSubgroupOf L) t := representative_mk L J _
  exact LinearMap.congr_fun (fixedRepresentation_eq ρ L J h) v

omit [TopologicalSpace K] [IsTopologicalAddGroup K] in

def averageWithRepresentatives (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K))
    (s : LevelQuotient L J → L) :
    (fixedSubmodule ρ J.toSubgroup) →ₗ[ℂ] (fixedSubmodule ρ J.toSubgroup) :=
  letI : Finite (LevelQuotient L J) := finite_levelQuotient L J hJL hLcompact hJopen
  letI := Fintype.ofFinite (LevelQuotient L J)
  (Fintype.card (LevelQuotient L J) : ℂ)⁻¹ •
    ∑ q : LevelQuotient L J,
      (ψ (Multiplicative.ofAdd (s q : K)) : ℂ)⁻¹ •
        fixedRepresentation ρ J (Multiplicative.ofAdd (s q : K))

def characterAverage (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K)) :
    (fixedSubmodule ρ J.toSubgroup) →ₗ[ℂ] (fixedSubmodule ρ J.toSubgroup) :=
  averageWithRepresentatives ρ ψ L J hJL hLcompact hJopen (representative L J)

def eigenspace (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L : AddSubgroup K) : Submodule ℂ V where
  carrier := {v | ∀ t ∈ L, ρ (Multiplicative.ofAdd t) v =
    (ψ (Multiplicative.ofAdd t) : ℂ) • v}
  zero_mem' := by intro t ht; simp
  add_mem' := by intro v w hv hw t ht; simp [hv t ht, hw t ht, smul_add]
  smul_mem' := by
    intro a v hv t ht
    rw [map_smul, hv t ht, smul_comm]

private theorem characterAverage_isProj (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K))
    (hψJ : ∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1) :
    LinearMap.IsProj ((eigenspace ρ ψ L).comap (fixedSubmodule ρ J.toSubgroup).subtype)
      (characterAverage ρ ψ L J hJL hLcompact hJopen) := by
  classical
  letI : Finite (LevelQuotient L J) := finite_levelQuotient L J hJL hLcompact hJopen
  letI := Fintype.ofFinite (LevelQuotient L J)
  letI := Fintype.ofFinite (Multiplicative (LevelQuotient L J))
  letI : Invertible (Fintype.card (Multiplicative (LevelQuotient L J)) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  let τ := rootTwistedRepresentation (quotientRepresentation ρ L J)
    (MonoidHom.id _) (quotientCharacter ψ L J hψJ)
  have heq : characterAverage ρ ψ L J hJL hLcompact hJopen = τ.averageMap := by
    simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
      invOf_eq_inv]
    unfold characterAverage averageWithRepresentatives
    simp only [τ, rootTwistedRepresentation, MonoidHom.id_apply, Units.val_inv_eq_inv_val]
    rw [Fintype.card_congr (Multiplicative.ofAdd : LevelQuotient L J ≃
      Multiplicative (LevelQuotient L J))]
    congr 1
  have hinv : τ.invariants =
      (eigenspace ρ ψ L).comap (fixedSubmodule ρ J.toSubgroup).subtype := by
    ext v
    constructor
    · intro hv t ht
      have h := hv (Multiplicative.ofAdd (QuotientAddGroup.mk' (J.addSubgroupOf L) ⟨t, ht⟩))
      dsimp only [τ, rootTwistedRepresentation_apply] at h
      simp only [Units.val_inv_eq_inv_val, MonoidHom.id_apply] at h
      change ((quotientCharacter ψ L J hψJ _ : ℂ)⁻¹) •
        quotientRepresentation ρ L J _ v = v at h
      rw [quotientRepresentation_mk, quotientCharacter_mk] at h
      have hh := congrArg (fun w : fixedSubmodule ρ J.toSubgroup =>
        (ψ (Multiplicative.ofAdd t) : ℂ) • (w : V)) h
      simpa [fixedRepresentation, smul_smul] using hh
    · intro hv g
      dsimp only [τ, rootTwistedRepresentation_apply]
      simp only [Units.val_inv_eq_inv_val, MonoidHom.id_apply]
      change ((quotientCharacter ψ L J hψJ g : ℂ)⁻¹) •
        quotientRepresentation ρ L J g v = v
      apply Subtype.ext
      change (ψ (Multiplicative.ofAdd (representative L J (Multiplicative.toAdd g) : K)) : ℂ)⁻¹ •
        ρ (Multiplicative.ofAdd (representative L J (Multiplicative.toAdd g) : K)) (v : V) = v
      have hh : ρ (Multiplicative.ofAdd (representative L J (Multiplicative.toAdd g) : K)) (v : V) =
          (ψ (Multiplicative.ofAdd (representative L J (Multiplicative.toAdd g) : K)) : ℂ) • (v : V) :=
        hv _ (representative L J (Multiplicative.toAdd g)).property
      rw [hh]
      simp
  rw [heq, ← hinv]
  exact τ.isProj_averageMap

theorem characterAverage_range (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K))
    (hψJ : ∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1) :
    LinearMap.range ((fixedSubmodule ρ J.toSubgroup).subtype.comp
        (characterAverage ρ ψ L J hJL hLcompact hJopen)) = eigenspace ρ ψ L := by
  have hp := characterAverage_isProj ρ ψ L J hJL hLcompact hJopen hψJ
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact hp.map_mem w
  · intro hv
    have hvJ : v ∈ fixedSubmodule ρ J.toSubgroup := by
      intro j
      have h := hv (Multiplicative.toAdd (j : Multiplicative K)) (hJL j.property)
      have hψ : ψ (j : Multiplicative K) = 1 := hψJ _ j.property
      simpa [hψ] using h
    refine ⟨⟨v, hvJ⟩, ?_⟩
    change (characterAverage ρ ψ L J hJL hLcompact hJopen ⟨v, hvJ⟩ : V) = v
    exact congrArg Subtype.val (hp.map_id ⟨v, hvJ⟩ hv)

private def ambientAverage (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K)) : V →ₗ[ℂ] V :=
  letI : Finite (LevelQuotient L J) := finite_levelQuotient L J hJL hLcompact hJopen
  letI := Fintype.ofFinite (LevelQuotient L J)
  (Fintype.card (LevelQuotient L J) : ℂ)⁻¹ • ∑ x : LevelQuotient L J,
    (ψ (Multiplicative.ofAdd (representative L J x : K)) : ℂ)⁻¹ •
      ρ (Multiplicative.ofAdd (representative L J x : K))

private theorem ambientAverage_apply (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K))
    (v : fixedSubmodule ρ J.toSubgroup) :
    (characterAverage ρ ψ L J hJL hLcompact hJopen v : V) =
      ambientAverage ρ ψ L J hJL hLcompact hJopen (v : V) := by
  classical
  simp [characterAverage, averageWithRepresentatives, ambientAverage, fixedRepresentation]

private theorem ambientAverage_eigen (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J : AddSubgroup K) (hJL : J ≤ L)
    (hLcompact : IsCompact (L : Set K)) (hJopen : IsOpen (J : Set K))
    (v : V) (hv : v ∈ eigenspace ρ ψ L) :
    ambientAverage ρ ψ L J hJL hLcompact hJopen v = v := by
  classical
  letI : Finite (LevelQuotient L J) := finite_levelQuotient L J hJL hLcompact hJopen
  letI := Fintype.ofFinite (LevelQuotient L J)
  have heq (x : LevelQuotient L J) :
      (ψ (Multiplicative.ofAdd (representative L J x : K)) : ℂ)⁻¹ •
        ρ (Multiplicative.ofAdd (representative L J x : K)) v = v := by
    rw [hv _ (representative L J x).property]
    simp
  simp only [ambientAverage, LinearMap.smul_apply, LinearMap.sum_apply, heq, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp

private theorem ambientAverage_commute (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J J' : AddSubgroup K)
    (hJL : J ≤ L) (hJ'L : J' ≤ L) (hLcompact : IsCompact (L : Set K))
    (hJopen : IsOpen (J : Set K)) (hJ'open : IsOpen (J' : Set K)) :
    Commute (ambientAverage ρ ψ L J hJL hLcompact hJopen)
      (ambientAverage ρ ψ L J' hJ'L hLcompact hJ'open) := by
  classical
  letI : Finite (LevelQuotient L J) := finite_levelQuotient L J hJL hLcompact hJopen
  letI := Fintype.ofFinite (LevelQuotient L J)
  letI : Finite (LevelQuotient L J') := finite_levelQuotient L J' hJ'L hLcompact hJ'open
  letI := Fintype.ofFinite (LevelQuotient L J')
  unfold ambientAverage
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_right
  intro j hj
  apply Commute.smul_right
  apply Commute.symm
  apply Commute.sum_right
  intro i hi
  apply Commute.smul_right
  exact (Commute.all (Multiplicative.ofAdd (representative L J' j : K))
    (Multiplicative.ofAdd (representative L J i : K))).map ρ

theorem characterAverage_refinement (ρ : Representation ℂ (Multiplicative K) V)
    (ψ : Multiplicative K →* ℂˣ) (L J J' : AddSubgroup K)
    (hJL : J ≤ L) (hJ'L : J' ≤ L) (hJ'J : J' ≤ J)
    (hLcompact : IsCompact (L : Set K))
    (hJopen : IsOpen (J : Set K)) (hJ'open : IsOpen (J' : Set K))
    (hψJ : ∀ j ∈ J, ψ (Multiplicative.ofAdd j) = 1)
    (v : V) (hv : v ∈ fixedSubmodule ρ J.toSubgroup)
    (hv' : v ∈ fixedSubmodule ρ J'.toSubgroup) :
    (characterAverage ρ ψ L J hJL hLcompact hJopen ⟨v, hv⟩ : V) =
      (characterAverage ρ ψ L J' hJ'L hLcompact hJ'open ⟨v, hv'⟩ : V) := by
  let A := ambientAverage ρ ψ L J hJL hLcompact hJopen
  let B := ambientAverage ρ ψ L J' hJ'L hLcompact hJ'open
  have hA : A v ∈ eigenspace ρ ψ L := by
    rw [← ambientAverage_apply ρ ψ L J hJL hLcompact hJopen ⟨v, hv⟩]
    exact (characterAverage_isProj ρ ψ L J hJL hLcompact hJopen hψJ).map_mem ⟨v, hv⟩
  have hB : B v ∈ eigenspace ρ ψ L := by
    rw [← ambientAverage_apply ρ ψ L J' hJ'L hLcompact hJ'open ⟨v, hv'⟩]
    exact (characterAverage_isProj ρ ψ L J' hJ'L hLcompact hJ'open
      (fun j hj => hψJ j (hJ'J hj))).map_mem ⟨v, hv'⟩
  have hc := LinearMap.congr_fun
    (ambientAverage_commute ρ ψ L J J' hJL hJ'L hLcompact hJopen hJ'open).eq v
  change A (B v) = B (A v) at hc
  rw [ambientAverage_apply ρ ψ L J hJL hLcompact hJopen ⟨v, hv⟩,
    ambientAverage_apply ρ ψ L J' hJ'L hLcompact hJ'open ⟨v, hv'⟩]
  calc A v = B (A v) := (ambientAverage_eigen ρ ψ L J' hJ'L hLcompact hJ'open (A v) hA).symm
    _ = A (B v) := hc.symm
    _ = B v := ambientAverage_eigen ρ ψ L J hJL hLcompact hJopen (B v) hB

end AdditiveRoot

end DedekindZetaZeroFree.KPRootAverage

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.LocalPGLCoverModules
section









noncomputable section

namespace DedekindZetaZeroFree.KPLocalSmoothRepresentation

open scoped NumberField NNReal
open NumberField IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F)) (m : ℕ)

abbrev FiniteCover := KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)

@[instance_reducible] def finiteCoverTopology : TopologicalSpace (FiniteCover F ζ hζ w) :=
  KPPGLLocalCover.finiteTopology F ζ hζ w m

local instance : (KPPGLLocalCover.scalarSubgroup F (Sum.inr w)).Normal :=
  KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)

def ordinaryPGLMap : KPPGLLocalCover.LocalPGL2 F (Sum.inr w) →*
    KPRankOneInduction.PGL2 F w :=
  QuotientGroup.lift (KPPGLLocalCover.scalarSubgroup F (Sum.inr w))
    Matrix.ProjGenLinGroup.mk (by
      intro g hg
      rw [Matrix.ProjGenLinGroup.ker_mk]
      exact KPPGLLocalCover.scalarSubgroup_le_center F (Sum.inr w) hg)

def projection : FiniteCover F ζ hζ w →* KPRankOneInduction.PGL2 F w :=
  (ordinaryPGLMap F w).comp (KPPGLLocalCover.projection F ζ hζ (Sum.inr w))

abbrev Borel := KPRankOneInduction.coveredBorel F w (projection F ζ hζ w)
abbrev Torus := KPRankOneInduction.coveredTorus F w (projection F ζ hζ w)
abbrev deltaB := KPRankOneInduction.deltaB F w (projection F ζ hζ w)
abbrev dB := KPRankOneInduction.dB F w (projection F ζ hζ w)

abbrev compactOpenLevel :=
  letI := finiteCoverTopology F ζ hζ w m
  CompactOpenLevel (FiniteCover F ζ hζ w)

abbrev Induced {E : Type*} [AddCommGroup E] [Module ℂ E]
    (τ : Representation ℂ (Borel F ζ hζ w) E) :=
  letI := finiteCoverTopology F ζ hζ w m
  SmoothInd (Borel F ζ hζ w) τ (dB F ζ hζ w)

abbrev inflatedRepresentation {E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : Borel F ζ hζ w →* Torus F ζ hζ w)
    (τ : Representation ℂ (Torus F ζ hζ w) E) :=
  KPRankOneInduction.inflatedTorusRepresentation F w (projection F ζ hζ w) q τ

abbrev PrincipalSeries {E : Type*} [AddCommGroup E] [Module ℂ E]
    (q : Borel F ζ hζ w →* Torus F ζ hζ w)
    (τ : Representation ℂ (Torus F ζ hζ w) E) :=
  Induced F ζ hζ w m (inflatedRepresentation F ζ hζ w q τ)

def upperRoot : Multiplicative (KPRankOneInduction.LocalField F w) →*
    FiniteCover F ζ hζ w where
  toFun t := KPPGLLocalCover.N F ζ hζ (Sum.inr w) (Multiplicative.toAdd t)
  map_one' := by
    change KPPGLLocalCover.N F ζ hζ (Sum.inr w)
      (0 : KPHilbert.Completion F (Sum.inr w)) = 1
    have h := KPPGLLocalCover.N_add F ζ hζ (Sum.inr w) 0 0
    simpa only [add_zero, mul_eq_left] using h.symm
  map_mul' t u := KPPGLLocalCover.N_add F ζ hζ (Sum.inr w) _ _

def lowerRoot : Multiplicative (KPRankOneInduction.LocalField F w) →*
    FiniteCover F ζ hζ w where
  toFun t := KPPGLLocalCover.LowerN F ζ hζ (Sum.inr w) (Multiplicative.toAdd t)
  map_one' := by
    change KPPGLLocalCover.LowerN F ζ hζ (Sum.inr w)
      (0 : KPHilbert.Completion F (Sum.inr w)) = 1
    have h := KPPGLLocalCover.LowerN_add F ζ hζ (Sum.inr w) 0 0
    simpa only [add_zero, mul_eq_left] using h.symm
  map_mul' t u := KPPGLLocalCover.LowerN_add F ζ hζ (Sum.inr w) _ _

abbrev OrdinaryCoinvariants {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V) :=
  RootCoinvariants ρ (upperRoot F ζ hζ w) 1

abbrev TwistedCoinvariants {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V)
    (ψ : Multiplicative (KPRankOneInduction.LocalField F w) →* ℂˣ) :=
  RootCoinvariants ρ (upperRoot F ζ hζ w) ψ

def continuousUpperRoot (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    ContinuousMonoidHom (Multiplicative (KPRankOneInduction.LocalField F w))
      (FiniteCover F ζ hζ w) := by
  letI := finiteCoverTopology F ζ hζ w m
  exact ⟨upperRoot F ζ hζ w,
    (KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm).1⟩

end DedekindZetaZeroFree.KPLocalSmoothRepresentation

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPLocalSmoothRepresentation

open scoped NumberField NNReal
open NumberField IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F)) (m : ℕ)

local instance : (KPPGLLocalCover.scalarSubgroup F (Sum.inr w)).Normal :=
  KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)

def genericGenuine {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : rootsOfUnity 3 F →* ℂˣ)
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V) : Prop :=
  ∀ z v, ρ (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr w) z) v =
    (χ z : ℂ) • v

def genuine {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V) : Prop :=
  genericGenuine F ζ hζ w
    ((KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)) ρ

def smoothGenuine {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V) : Prop :=
  letI := finiteCoverTopology F ζ hζ w m
  SmoothRepresentation ρ ∧ genuine F ζ hζ w ρ

abbrev admissible {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V) :=
  letI := finiteCoverTopology F ζ hζ w m
  Admissible ρ

abbrev LocallyConstantSections {E : Type*} [AddCommGroup E] [Module ℂ E]
    (τ : Representation ℂ (Borel F ζ hζ w) E) :=
  letI := finiteCoverTopology F ζ hζ w m
  LCSections (Borel F ζ hζ w) τ (dB F ζ hζ w)

def scalarRepresentation {H : Type*} [Group H] (χ : H →* ℂˣ) :
    Representation ℂ H ℂ where
  toFun h := (χ h : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' h k := by ext; simp [mul_smul, mul_comm]

abbrev ScalarInduced (χ : Borel F ζ hζ w →* ℂˣ) :=
  Induced F ζ hζ w m (scalarRepresentation χ)

abbrev SmoothScalarInduced (χ : Borel F ζ hζ w →* ℂˣ) :=
  CanonicalSmoothModule (ScalarInduced F ζ hζ w m χ)

abbrev TorusSections (H : Subgroup (Torus F ζ hζ w)) (χ : H →* ℂˣ) :=
  EqSections H (scalarRepresentation χ) 1

abbrev SmoothTorusSections (H : Subgroup (Torus F ζ hζ w)) (χ : H →* ℂˣ) :=
  letI := finiteCoverTopology F ζ hζ w m
  SmoothInd H (scalarRepresentation χ) 1

abbrev CanonicalTorusSections (H : Subgroup (Torus F ζ hζ w)) (χ : H →* ℂˣ) :=
  CanonicalSmoothModule (SmoothTorusSections F ζ hζ w m H χ)

def scalarInducedRepresentation
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (χ : Borel F ζ hζ w →* ℂˣ) :
    Representation ℂ (FiniteCover F ζ hζ w) (ScalarInduced F ζ hζ w m χ) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  exact smoothIndRepresentation (Borel F ζ hζ w) (scalarRepresentation χ) (dB F ζ hζ w)

abbrev ScalarLevel (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (χ : Borel F ζ hζ w →* ℂˣ) (J : compactOpenLevel F ζ hζ w m) :=
  letI := finiteCoverTopology F ζ hζ w m
  fixedSubmodule (V := ScalarInduced F ζ hζ w m χ)
    (scalarInducedRepresentation F ζ hζ w m hm χ)
    (J.toOpenSubgroup : Subgroup (FiniteCover F ζ hζ w))

abbrev CanonicalScalarLevel (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (χ : Borel F ζ hζ w →* ℂˣ) (J : compactOpenLevel F ζ hζ w m) :=
  letI := finiteCoverTopology F ζ hζ w m
  letI : AddCommGroup (ScalarInduced F ζ hζ w m χ) := inferInstance
  CanonicalSmoothModule (ScalarLevel F ζ hζ w m hm χ J)

def scalarValue (χ : Borel F ζ hζ w →* ℂˣ)
    (f : ScalarInduced F ζ hζ w m χ) (g : FiniteCover F ζ hζ w) : ℂ :=
  f.val.val g

theorem scalarValue_covariance
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (χ : Borel F ζ hζ w →* ℂˣ)
    (f : ScalarInduced F ζ hζ w m χ) (b : Borel F ζ hζ w)
    (g : FiniteCover F ζ hζ w) :
    scalarValue F ζ hζ w m χ f (b.val * g) =
      ((((dB F ζ hζ w b : ℝ≥0) : ℝ) : ℂ)) * (χ b : ℂ) *
        scalarValue F ζ hζ w m χ f g := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  have hf := f.val.property b g
  rw [normalizedSectionRepresentation_apply] at hf
  simpa [scalarValue, scalarRepresentation, smul_eq_mul, mul_assoc] using hf

def scalarLevelValue (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (χ : Borel F ζ hζ w →* ℂˣ) (J : compactOpenLevel F ζ hζ w m)
    (f : ScalarLevel F ζ hζ w m hm χ J) (g : FiniteCover F ζ hζ w) : ℂ :=
  scalarValue F ζ hζ w m χ f.val g

@[simp] theorem scalarInducedRepresentation_apply
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (χ : Borel F ζ hζ w →* ℂˣ) (a g : FiniteCover F ζ hζ w)
    (f : ScalarInduced F ζ hζ w m χ) :
    scalarValue F ζ hζ w m χ
      (scalarInducedRepresentation F ζ hζ w m hm χ a f) g =
      scalarValue F ζ hζ w m χ f (g * a) := rfl

theorem scalarLevelValue_right_invariant
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (χ : Borel F ζ hζ w →* ℂˣ) (J : compactOpenLevel F ζ hζ w m)
    (f : ScalarLevel F ζ hζ w m hm χ J)
    (g j : FiniteCover F ζ hζ w)
    (hj : letI := finiteCoverTopology F ζ hζ w m; j ∈ J.toOpenSubgroup) :
    scalarLevelValue F ζ hζ w m hm χ J f (g * j) =
      scalarLevelValue F ζ hζ w m hm χ J f g := by
  letI := finiteCoverTopology F ζ hζ w m
  exact congrArg (fun v => scalarValue F ζ hζ w m χ v g) (f.property ⟨j, hj⟩)

def torusSectionRepresentation
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (H : Subgroup (Torus F ζ hζ w)) (χ : H →* ℂˣ) :
    Representation ℂ (Torus F ζ hζ w) (SmoothTorusSections F ζ hζ w m H χ) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  exact smoothIndRepresentation H (scalarRepresentation χ) 1

abbrev torusCompactOpenLevel :=
  letI := finiteCoverTopology F ζ hζ w m
  CompactOpenLevel (Torus F ζ hζ w)

abbrev TorusLevel (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (H : Subgroup (Torus F ζ hζ w)) (χ : H →* ℂˣ)
    (J : torusCompactOpenLevel F ζ hζ w m) :=
  letI := finiteCoverTopology F ζ hζ w m
  fixedSubmodule (V := SmoothTorusSections F ζ hζ w m H χ)
    (torusSectionRepresentation F ζ hζ w m hm H χ)
    (J.toOpenSubgroup : Subgroup (Torus F ζ hζ w))

abbrev ContinuousWhittaker {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V)
    (ψ : ContinuousMonoidHom (Multiplicative (KPRankOneInduction.LocalField F w)) ℂˣ) :=
  letI := finiteCoverTopology F ζ hζ w m
  Whittaker (canonicalSmoothRepresentation ρ)
    (continuousUpperRoot F ζ hζ w m hm) ψ

end DedekindZetaZeroFree.KPLocalSmoothRepresentation

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.BruhatChartsAndCompactTransversal
section






noncomputable section

set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree.KPJacquetBruhatCharts

open scoped NumberField
open NumberField IsDedekindDomain
open KPLocalSmoothRepresentation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F)) (m : ℕ)

def ordinaryOmega : Set (KPRankOneInduction.PGL2 F w) :=
  {g | ∃ A : KPRankOneInduction.GL2 F w,
    Matrix.ProjGenLinGroup.mk A = g ∧ A 1 0 ≠ 0}

def ordinaryDelta : Set (KPRankOneInduction.PGL2 F w) :=
  {g | ∃ A : KPRankOneInduction.GL2 F w,
    Matrix.ProjGenLinGroup.mk A = g ∧ A 1 1 ≠ 0}

def omega : Set (FiniteCover F ζ hζ w) :=
  projection F ζ hζ w ⁻¹' ordinaryOmega F w

def delta : Set (FiniteCover F ζ hζ w) :=
  projection F ζ hζ w ⁻¹' ordinaryDelta F w

private theorem entry_zero_iff (A B : KPRankOneInduction.GL2 F w)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B)
    (i j : Fin 2) : A i j = 0 ↔ B i j = 0 := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
  fin_cases j <;> simp [Units.ne_zero u]

private theorem entry_ratio_eq (A B : KPRankOneInduction.GL2 F w)
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B)
    (i j k : Fin 2) : A i j / A i k = B i j / B i k := by
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
  fin_cases j <;> fin_cases k <;> simp [mul_div_mul_right _ _ (Units.ne_zero u)]

theorem mem_ordinaryOmega_iff (A : KPRankOneInduction.GL2 F w) :
    Matrix.ProjGenLinGroup.mk A ∈ ordinaryOmega F w ↔ A 1 0 ≠ 0 := by
  constructor
  · rintro ⟨B, hB, hne⟩
    exact fun hz => hne ((entry_zero_iff F w A B hB.symm 1 0).mp hz)
  · exact fun h => ⟨A, rfl, h⟩

theorem mem_ordinaryDelta_iff (A : KPRankOneInduction.GL2 F w) :
    Matrix.ProjGenLinGroup.mk A ∈ ordinaryDelta F w ↔ A 1 1 ≠ 0 := by
  constructor
  · rintro ⟨B, hB, hne⟩
    exact fun hz => hne ((entry_zero_iff F w A B hB.symm 1 1).mp hz)
  · exact fun h => ⟨A, rfl, h⟩

def omegaCoordinate (g : omega F ζ hζ w) : KPRankOneInduction.LocalField F w :=
  let A := Classical.choose g.property
  A 1 1 / A 1 0

def deltaCoordinate (g : delta F ζ hζ w) : KPRankOneInduction.LocalField F w :=
  let A := Classical.choose g.property
  A 1 0 / A 1 1

theorem omegaCoordinate_eq (g : omega F ζ hζ w)
    (A : KPRankOneInduction.GL2 F w)
    (hA : Matrix.ProjGenLinGroup.mk A = projection F ζ hζ w g.val) :
    omegaCoordinate F ζ hζ w g = A 1 1 / A 1 0 := by
  exact entry_ratio_eq F w _ A ((Classical.choose_spec g.property).1.trans hA.symm) 1 1 0

theorem deltaCoordinate_eq (g : delta F ζ hζ w)
    (A : KPRankOneInduction.GL2 F w)
    (hA : Matrix.ProjGenLinGroup.mk A = projection F ζ hζ w g.val) :
    deltaCoordinate F ζ hζ w g = A 1 0 / A 1 1 := by
  exact entry_ratio_eq F w _ A ((Classical.choose_spec g.property).1.trans hA.symm) 1 0 1

 theorem projection_upper (x : KPRankOneInduction.LocalField F w) :
    projection F ζ hζ w (upperRoot F ζ hζ w (Multiplicative.ofAdd x)) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (KPRankOneInduction.LocalField F w) x) := rfl

 theorem projection_lower (y : KPRankOneInduction.LocalField F w) :
    projection F ζ hζ w (lowerRoot F ζ hζ w (Multiplicative.ofAdd y)) =
      Matrix.ProjGenLinGroup.mk
        (KPStandardLocalRootLifts.lowerN (KPRankOneInduction.LocalField F w) y) := rfl

 theorem projection_weyl : projection F ζ hζ w
    (KPPGLLocalCover.W F ζ hζ (Sum.inr w)) =
      Matrix.ProjGenLinGroup.mk
        (KPStandardLocalRootLifts.weylSwap (KPRankOneInduction.LocalField F w)) := rfl

 theorem borel_bottom_right (A : KPRankOneInduction.GL2 F w)
    (hA : A 1 0 = 0) : A 1 1 ≠ 0 := by
  intro hz
  exact A.det_ne_zero (by simp [Matrix.det_fin_two, hA, hz])

def omegaMap (p : Borel F ζ hζ w × KPRankOneInduction.LocalField F w) :
    omega F ζ hζ w :=
  ⟨p.1.val * KPPGLLocalCover.W F ζ hζ (Sum.inr w) *
    upperRoot F ζ hζ w (Multiplicative.ofAdd p.2), by
      obtain ⟨A, hA, hc⟩ := p.1.property
      refine ⟨A * KPStandardLocalRootLifts.weylSwap (KPRankOneInduction.LocalField F w) *
        KubotaRankTwo.n (KPRankOneInduction.LocalField F w) p.2, ?_, ?_⟩
      · rw [map_mul, map_mul, map_mul, map_mul, projection_upper, projection_weyl, hA]
      · simpa [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.n,
          Matrix.GeneralLinearGroup.mkOfDetNeZero] using borel_bottom_right F w A hc⟩

def deltaMap (p : Borel F ζ hζ w × KPRankOneInduction.LocalField F w) :
    delta F ζ hζ w :=
  ⟨p.1.val * lowerRoot F ζ hζ w (Multiplicative.ofAdd p.2), by
    obtain ⟨A, hA, hc⟩ := p.1.property
    refine ⟨A * KPStandardLocalRootLifts.lowerN (KPRankOneInduction.LocalField F w) p.2,
      ?_, ?_⟩
    · rw [map_mul, map_mul, projection_lower, hA]
    · simpa [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        KPStandardLocalRootLifts.lowerN, Matrix.GeneralLinearGroup.mkOfDetNeZero]
        using borel_bottom_right F w A hc⟩

 theorem upper_matrix_inv (x : KPRankOneInduction.LocalField F w) :
    (KubotaRankTwo.n (KPRankOneInduction.LocalField F w) x)⁻¹ =
      KubotaRankTwo.n (KPRankOneInduction.LocalField F w) (-x) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.n,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]

 theorem lower_matrix_inv (x : KPRankOneInduction.LocalField F w) :
    (KPStandardLocalRootLifts.lowerN (KPRankOneInduction.LocalField F w) x)⁻¹ =
      KPStandardLocalRootLifts.lowerN (KPRankOneInduction.LocalField F w) (-x) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, KPStandardLocalRootLifts.lowerN,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]

 theorem weyl_matrix_inv :
    (KPStandardLocalRootLifts.weylSwap (KPRankOneInduction.LocalField F w))⁻¹ =
      KPStandardLocalRootLifts.weylSwap (KPRankOneInduction.LocalField F w) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, KPStandardLocalRootLifts.weylSwap,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]

def omegaInverse (g : omega F ζ hζ w) :
    Borel F ζ hζ w × KPRankOneInduction.LocalField F w :=
  (⟨g.val * (KPPGLLocalCover.W F ζ hζ (Sum.inr w) *
    upperRoot F ζ hζ w (Multiplicative.ofAdd (omegaCoordinate F ζ hζ w g)))⁻¹,
    by
      obtain ⟨A, hA, hc⟩ := g.property
      refine ⟨A * (KPStandardLocalRootLifts.weylSwap (KPRankOneInduction.LocalField F w) *
        KubotaRankTwo.n (KPRankOneInduction.LocalField F w)
          (omegaCoordinate F ζ hζ w g))⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv, map_mul, map_mul, map_inv, map_mul,
          projection_upper, projection_weyl, hA]
      · rw [mul_inv_rev, upper_matrix_inv, weyl_matrix_inv,
          omegaCoordinate_eq F ζ hζ w g A hA]
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.n,
          KPStandardLocalRootLifts.weylSwap, Matrix.GeneralLinearGroup.mkOfDetNeZero,
          mul_div_cancel₀ _ hc]⟩, omegaCoordinate F ζ hζ w g)

def deltaInverse (g : delta F ζ hζ w) :
    Borel F ζ hζ w × KPRankOneInduction.LocalField F w :=
  (⟨g.val * (lowerRoot F ζ hζ w
    (Multiplicative.ofAdd (deltaCoordinate F ζ hζ w g)))⁻¹, by
      obtain ⟨A, hA, hd⟩ := g.property
      refine ⟨A * (KPStandardLocalRootLifts.lowerN (KPRankOneInduction.LocalField F w)
        (deltaCoordinate F ζ hζ w g))⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv, map_mul, map_inv, projection_lower, hA]
      · rw [lower_matrix_inv, deltaCoordinate_eq F ζ hζ w g A hA]
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          KPStandardLocalRootLifts.lowerN, Matrix.GeneralLinearGroup.mkOfDetNeZero,
          mul_div_cancel₀ _ hd]⟩,
    deltaCoordinate F ζ hζ w g)

private theorem omegaCoordinate_map
    (p : Borel F ζ hζ w × KPRankOneInduction.LocalField F w) :
    omegaCoordinate F ζ hζ w (omegaMap F ζ hζ w p) = p.2 := by
  obtain ⟨A, hA, hc⟩ := p.1.property
  rw [omegaCoordinate_eq F ζ hζ w _
    (A * KPStandardLocalRootLifts.weylSwap (KPRankOneInduction.LocalField F w) *
      KubotaRankTwo.n (KPRankOneInduction.LocalField F w) p.2) (by
        simp only [omegaMap, map_mul, projection_upper, projection_weyl, hA])]
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.n,
    KPStandardLocalRootLifts.weylSwap, Matrix.GeneralLinearGroup.mkOfDetNeZero, hc,
    borel_bottom_right F w A hc]

private theorem deltaCoordinate_map
    (p : Borel F ζ hζ w × KPRankOneInduction.LocalField F w) :
    deltaCoordinate F ζ hζ w (deltaMap F ζ hζ w p) = p.2 := by
  obtain ⟨A, hA, hc⟩ := p.1.property
  rw [deltaCoordinate_eq F ζ hζ w _
    (A * KPStandardLocalRootLifts.lowerN (KPRankOneInduction.LocalField F w) p.2) (by
      simp only [deltaMap, map_mul, projection_lower, hA])]
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    KPStandardLocalRootLifts.lowerN, Matrix.GeneralLinearGroup.mkOfDetNeZero, hc,
    borel_bottom_right F w A hc]

 theorem omega_left_inv : Function.LeftInverse (omegaInverse F ζ hζ w)
    (omegaMap F ζ hζ w) := by
  intro p
  apply Prod.ext
  · apply Subtype.ext
    change (omegaMap F ζ hζ w p).val *
      (KPPGLLocalCover.W F ζ hζ (Sum.inr w) * upperRoot F ζ hζ w
        (Multiplicative.ofAdd (omegaCoordinate F ζ hζ w (omegaMap F ζ hζ w p))))⁻¹ = _
    rw [omegaCoordinate_map]
    change (p.1.val * KPPGLLocalCover.W F ζ hζ (Sum.inr w) *
      upperRoot F ζ hζ w (Multiplicative.ofAdd p.2)) * _ = _
    group
  · exact omegaCoordinate_map F ζ hζ w p

 theorem omega_right_inv : Function.RightInverse (omegaInverse F ζ hζ w)
    (omegaMap F ζ hζ w) := by
  intro g
  apply Subtype.ext
  simp only [omegaMap, omegaInverse]
  group

 theorem delta_left_inv : Function.LeftInverse (deltaInverse F ζ hζ w)
    (deltaMap F ζ hζ w) := by
  intro p
  apply Prod.ext
  · apply Subtype.ext
    change (deltaMap F ζ hζ w p).val * (lowerRoot F ζ hζ w
      (Multiplicative.ofAdd (deltaCoordinate F ζ hζ w (deltaMap F ζ hζ w p))))⁻¹ = _
    rw [deltaCoordinate_map]
    change (p.1.val * lowerRoot F ζ hζ w (Multiplicative.ofAdd p.2)) * _ = _
    group
  · exact deltaCoordinate_map F ζ hζ w p

 theorem delta_right_inv : Function.RightInverse (deltaInverse F ζ hζ w)
    (deltaMap F ζ hζ w) := by
  intro g
  apply Subtype.ext
  simp only [deltaMap, deltaInverse]
  group

private theorem projection_continuous (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    Continuous (projection F ζ hζ w) := by
  letI := finiteCoverTopology F ζ hζ w m
  have hmap : Continuous (ordinaryPGLMap F w) := by
    apply (QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff).mp
    change Continuous (Matrix.ProjGenLinGroup.mk : KPRankOneInduction.GL2 F w →
      KPRankOneInduction.PGL2 F w)
    exact QuotientGroup.continuous_mk
  exact hmap.comp (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.2.1.continuous

private theorem ordinary_domain_open (j : Fin 2) :
    IsOpen {g : KPRankOneInduction.PGL2 F w | ∃ A : KPRankOneInduction.GL2 F w,
      Matrix.ProjGenLinGroup.mk A = g ∧ A 1 j ≠ 0} := by
  have hq : Topology.IsQuotientMap
      (Matrix.ProjGenLinGroup.mk : KPRankOneInduction.GL2 F w → KPRankOneInduction.PGL2 F w) :=
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap
  rw [← hq.isOpen_preimage]
  have he : (fun A : KPRankOneInduction.GL2 F w => A 1 j) ⁻¹' {0}ᶜ =
      Matrix.ProjGenLinGroup.mk ⁻¹'
        {g : KPRankOneInduction.PGL2 F w | ∃ A : KPRankOneInduction.GL2 F w,
          Matrix.ProjGenLinGroup.mk A = g ∧ A 1 j ≠ 0} := by
    ext A
    constructor
    · exact fun hn => ⟨A, rfl, hn⟩
    · rintro ⟨B, hB, hn⟩ hz
      exact hn ((entry_zero_iff F w A B hB.symm 1 j).mp hz)
  rw [← he]
  exact isClosed_singleton.isOpen_compl.preimage
    ((continuous_apply j).comp ((continuous_apply 1).comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (KPRankOneInduction.LocalField F w)))))

 def ordinaryCoordinate (j k : Fin 2)
    (g : {g : KPRankOneInduction.PGL2 F w | ∃ A : KPRankOneInduction.GL2 F w,
      Matrix.ProjGenLinGroup.mk A = g ∧ A 1 k ≠ 0}) : KPRankOneInduction.LocalField F w :=
  let A := Classical.choose g.property
  A 1 j / A 1 k

private theorem ordinaryCoordinate_continuous (j k : Fin 2) :
    Continuous (ordinaryCoordinate F w j k) := by
  have hq : IsOpenQuotientMap
      (Matrix.ProjGenLinGroup.mk : KPRankOneInduction.GL2 F w → KPRankOneInduction.PGL2 F w) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply ((hq.restrictPreimage _).continuous_comp_iff).mp
  have he : (ordinaryCoordinate F w j k) ∘
      Set.restrictPreimage
        {g : KPRankOneInduction.PGL2 F w | ∃ A : KPRankOneInduction.GL2 F w,
          Matrix.ProjGenLinGroup.mk A = g ∧ A 1 k ≠ 0} Matrix.ProjGenLinGroup.mk =
      (fun A => A.val 1 j / A.val 1 k) := by
    funext A
    exact entry_ratio_eq F w _ A.val
      (Classical.choose_spec A.property).1 1 j k
  rw [he]
  apply Continuous.div
  · exact (continuous_apply j).comp ((continuous_apply 1).comp
      ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (KPRankOneInduction.LocalField F w))).comp continuous_subtype_val))
  · exact (continuous_apply k).comp ((continuous_apply 1).comp
      ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (KPRankOneInduction.LocalField F w))).comp continuous_subtype_val))
  · intro A
    obtain ⟨B, hB, hn⟩ := A.property
    exact fun hz => hn ((entry_zero_iff F w A.val B hB.symm 1 k).mp hz)

 theorem omegaCoordinate_continuous (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    Continuous (omegaCoordinate F ζ hζ w) := by
  letI := finiteCoverTopology F ζ hζ w m
  let f : omega F ζ hζ w → ordinaryOmega F w :=
    fun g => ⟨projection F ζ hζ w g.val, g.property⟩
  have hf : Continuous f :=
    ((projection_continuous F ζ hζ w m hm).comp continuous_subtype_val).subtype_mk _
  have hh : Continuous (fun g => ordinaryCoordinate F w 1 0 (f g)) :=
    (ordinaryCoordinate_continuous F w 1 0).comp hf
  apply hh.congr
  intro g
  rfl

 theorem deltaCoordinate_continuous (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    Continuous (deltaCoordinate F ζ hζ w) := by
  letI := finiteCoverTopology F ζ hζ w m
  let f : delta F ζ hζ w → ordinaryDelta F w :=
    fun g => ⟨projection F ζ hζ w g.val, g.property⟩
  have hf : Continuous f :=
    ((projection_continuous F ζ hζ w m hm).comp continuous_subtype_val).subtype_mk _
  have hh : Continuous (fun g => ordinaryCoordinate F w 0 1 (f g)) :=
    (ordinaryCoordinate_continuous F w 0 1).comp hf
  apply hh.congr
  intro g
  rfl

def omegaHomeomorph (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    (Borel F ζ hζ w × KPRankOneInduction.LocalField F w) ≃ₜ omega F ζ hζ w := by
  letI := finiteCoverTopology F ζ hζ w m
  exact {
    toFun := omegaMap F ζ hζ w
    invFun := omegaInverse F ζ hζ w
    left_inv := omega_left_inv F ζ hζ w
    right_inv := omega_right_inv F ζ hζ w
    continuous_toFun := by
      letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
      have hN := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm).1
      apply Continuous.subtype_mk
      change Continuous (fun p : Borel F ζ hζ w × KPRankOneInduction.LocalField F w =>
        p.1.val * KPPGLLocalCover.W F ζ hζ (Sum.inr w) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr w) p.2)
      exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
        (hN.comp continuous_snd)
    continuous_invFun := by
      letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
      have hx := omegaCoordinate_continuous F ζ hζ w m hm
      have hN := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm).1
      exact (continuous_subtype_val.mul
        (continuous_const.mul (hN.comp hx)).inv).subtype_mk _ |>.prodMk hx }

def deltaHomeomorph (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    (Borel F ζ hζ w × KPRankOneInduction.LocalField F w) ≃ₜ delta F ζ hζ w := by
  letI := finiteCoverTopology F ζ hζ w m
  exact {
    toFun := deltaMap F ζ hζ w
    invFun := deltaInverse F ζ hζ w
    left_inv := delta_left_inv F ζ hζ w
    right_inv := delta_right_inv F ζ hζ w
    continuous_toFun := by
      letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
      have hL := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm).2.1
      exact ((continuous_subtype_val.comp continuous_fst).mul
        (hL.comp continuous_snd)).subtype_mk _
    continuous_invFun := by
      letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
      have hy := deltaCoordinate_continuous F ζ hζ w m hm
      have hL := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm).2.1
      exact (continuous_subtype_val.mul (hL.comp hy).inv).subtype_mk _ |>.prodMk hy }

theorem overlap_coordinates (g : FiniteCover F ζ hζ w)
    (hΩ : g ∈ omega F ζ hζ w) (hΔ : g ∈ delta F ζ hζ w) :
    omegaCoordinate F ζ hζ w ⟨g, hΩ⟩ =
      (deltaCoordinate F ζ hζ w ⟨g, hΔ⟩)⁻¹ ∧
    omegaCoordinate F ζ hζ w ⟨g, hΩ⟩ ≠ 0 ∧
    deltaCoordinate F ζ hζ w ⟨g, hΔ⟩ ≠ 0 := by
  obtain ⟨A, hA, hc⟩ := hΩ
  have hd : A 1 1 ≠ 0 := (mem_ordinaryDelta_iff F w A).mp (hA.symm ▸ hΔ)
  rw [omegaCoordinate_eq F ζ hζ w _ A hA, deltaCoordinate_eq F ζ hζ w _ A hA]
  exact ⟨(inv_div _ _).symm, div_ne_zero hd hc, div_ne_zero hc hd⟩

theorem omega_complement :
    (omega F ζ hζ w)ᶜ = (Borel F ζ hζ w : Set (FiniteCover F ζ hζ w)) := by
  ext g
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (projection F ζ hζ w g)
  change (¬ projection F ζ hζ w g ∈ ordinaryOmega F w) ↔
    ∃ B : KPRankOneInduction.GL2 F w, Matrix.ProjGenLinGroup.mk B =
      projection F ζ hζ w g ∧ B 1 0 = 0
  rw [← hA, mem_ordinaryOmega_iff]
  constructor
  · exact fun h => ⟨A, rfl, not_ne_iff.mp h⟩
  · rintro ⟨B, hB, hz⟩
    exact not_ne_iff.mpr ((entry_zero_iff F w A B hB.symm 1 0).mpr hz)

theorem charts_cover : omega F ζ hζ w ∪ delta F ζ hζ w = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (projection F ζ hζ w g)
  by_cases hc : A 1 0 = 0
  · right
    refine ⟨A, hA, ?_⟩
    intro hd
    exact A.det_ne_zero (by simp [Matrix.det_fin_two, hc, hd])
  · left
    exact ⟨A, hA, hc⟩

theorem closed_cell_coordinate (g : delta F ζ hζ w) :
    g.val ∈ Borel F ζ hζ w ↔ deltaCoordinate F ζ hζ w g = 0 := by
  obtain ⟨A, hA, hd⟩ := g.property
  rw [deltaCoordinate_eq F ζ hζ w g A hA, div_eq_zero_iff]
  simp only [hd, or_false]
  change g.val ∈ (Borel F ζ hζ w : Set (FiniteCover F ζ hζ w)) ↔ _
  rw [← omega_complement F ζ hζ w]
  change (¬ projection F ζ hζ w g.val ∈ ordinaryOmega F w) ↔ _
  rw [← hA, mem_ordinaryOmega_iff, not_ne_iff]

theorem charts_open_and_borel_closed
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    IsOpen (omega F ζ hζ w) ∧ IsOpen (delta F ζ hζ w) ∧
      IsClosed (Borel F ζ hζ w : Set (FiniteCover F ζ hζ w)) := by
  letI := finiteCoverTopology F ζ hζ w m
  have hΩ : IsOpen (omega F ζ hζ w) :=
    (ordinary_domain_open F w 0).preimage (projection_continuous F ζ hζ w m hm)
  have hΔ : IsOpen (delta F ζ hζ w) :=
    (ordinary_domain_open F w 1).preimage (projection_continuous F ζ hζ w m hm)
  exact ⟨hΩ, hΔ, omega_complement F ζ hζ w ▸ hΩ.isClosed_compl⟩

def compactTransversal : Set (FiniteCover F ζ hζ w) :=
  (fun x : KPRankOneInduction.LocalField F w =>
    KPPGLLocalCover.W F ζ hζ (Sum.inr w) *
      upperRoot F ζ hζ w (Multiplicative.ofAdd x)) ''
      (KPLocalCube.LocalIntegers F w : Set (KPRankOneInduction.LocalField F w)) ∪
  (fun y : KPRankOneInduction.LocalField F w =>
    lowerRoot F ζ hζ w (Multiplicative.ofAdd y)) ''
      (KPLocalCube.LocalIntegers F w : Set (KPRankOneInduction.LocalField F w))

theorem compactTransversal_isCompact
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteCoverTopology F ζ hζ w m
    IsCompact (compactTransversal F ζ hζ w) := by
  letI : ValuativeRel (KPRankOneInduction.LocalField F w) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F w
  letI : IsNonarchimedeanLocalField (KPRankOneInduction.LocalField F w) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F w
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  have hO : IsCompact (KPLocalCube.LocalIntegers F w :
      Set (KPRankOneInduction.LocalField F w)) :=
    IsNonarchimedeanLocalField.isCompact_closedBall (KPRankOneInduction.LocalField F w) 1
  obtain ⟨hN, hL, _⟩ := KPPGLLocalCover.finite_lifts_continuous F ζ hζ w m hm
  exact (hO.image (continuous_const.mul hN)).union (hO.image hL)

theorem borel_mul_compactTransversal :
    (fun p : Borel F ζ hζ w × FiniteCover F ζ hζ w => p.1.val * p.2) ''
      (Set.univ ×ˢ compactTransversal F ζ hζ w) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  by_cases hc : g ∈ omega F ζ hζ w
  · let q : omega F ζ hζ w := ⟨g, hc⟩
    let x := omegaCoordinate F ζ hζ w q
    by_cases hx : x ∈ (KPLocalCube.LocalIntegers F w : Set (KPRankOneInduction.LocalField F w))
    · refine ⟨((omegaInverse F ζ hζ w q).1,
        KPPGLLocalCover.W F ζ hζ (Sum.inr w) *
          upperRoot F ζ hζ w (Multiplicative.ofAdd x)), ⟨Set.mem_univ _, ?_⟩, ?_⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · change (omegaInverse F ζ hζ w q).1.val * _ = g
        have h := congrArg Subtype.val (omega_right_inv F ζ hζ w q)
        simpa only [omegaMap, omegaInverse, mul_assoc] using h
    · obtain ⟨A, hA, hAc⟩ := hc
      have hd : A 1 1 ≠ 0 := by
        intro hz
        have hx0 : x = 0 := by
          dsimp [x, q]
          rw [omegaCoordinate_eq F ζ hζ w _ A hA, hz, zero_div]

        have hxmem : x ∈ (KPLocalCube.LocalIntegers F w :
            Set (KPRankOneInduction.LocalField F w)) := hx0 ▸ (KPLocalCube.LocalIntegers F w).zero_mem
        exact hx hxmem
      have hxi : x⁻¹ ∈ (KPLocalCube.LocalIntegers F w : Set (KPRankOneInduction.LocalField F w)) :=
        (Valuation.val_le_one_or_val_inv_le_one
          (ClassFieldTheory.finitePlaceCompletionValuativeRel F w).valuation x).resolve_left hx
      let q' : delta F ζ hζ w := ⟨g, ⟨A, hA, hd⟩⟩
      let y := deltaCoordinate F ζ hζ w q'
      have hxy : y = x⁻¹ := by
        dsimp [y, x, q, q']
        rw [omegaCoordinate_eq F ζ hζ w _ A hA, deltaCoordinate_eq F ζ hζ w _ A hA]
        exact (inv_div _ _).symm
      refine ⟨((deltaInverse F ζ hζ w q').1,
        lowerRoot F ζ hζ w (Multiplicative.ofAdd y)), ⟨Set.mem_univ _, ?_⟩, ?_⟩
      · exact Or.inr ⟨y, hxy ▸ hxi, rfl⟩
      · exact congrArg Subtype.val (delta_right_inv F ζ hζ w q')
  · have hgB : g ∈ Borel F ζ hζ w := by
      change g ∈ (Borel F ζ hζ w : Set (FiniteCover F ζ hζ w))
      rw [← omega_complement]
      exact hc
    refine ⟨(⟨g, hgB⟩, 1), ⟨Set.mem_univ _, ?_⟩, mul_one g⟩
    right
    refine ⟨0, (KPLocalCube.LocalIntegers F w).zero_mem, ?_⟩
    exact (lowerRoot F ζ hζ w).map_one

end DedekindZetaZeroFree.KPJacquetBruhatCharts

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.LocalPGL.IntegralTriangularization
section







open scoped NumberField Valued
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualFiniteBorel.IwasawaProof
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance : IsNonarchimedeanLocalField (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q

local instance : (Valued.v : Valuation (q.adicCompletion F)
    (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _

private theorem mem_integer (x : q.adicCompletion F) :
    x ∈ KPTameCompact.O F q ↔ Valued.v x ≤ 1 := by
  rw [Valuation.mem_integer_iff]
  exact ((ValuativeRel.isEquiv (Valued.v : Valuation (q.adicCompletion F)
    (WithZero (Multiplicative ℤ))) (ValuativeRel.valuation (q.adicCompletion F))).le_iff_le
    (x := x) (y := 1)).symm.trans (by simp)

private theorem triangularize_pivot (g : KPLocalCover.LocalGL2 F (Sum.inr q))
    (h : Valued.v (g 1 0) ≤ Valued.v (g 1 1)) :
    ∃ k : KPTameCompact.K0 F q, (g * KPTameCompact.inclusion F q k) 1 0 = 0 := by
  have hd : g 1 1 ≠ 0 := by
    intro hd
    have hc : g 1 0 = 0 := by
      apply (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).map_eq_zero_iff.mp
      exact le_antisymm (by simpa [hd] using h) zero_le
    exact Matrix.GeneralLinearGroup.det_ne_zero g (by simp [Matrix.det_fin_two, hd, hc])
  have ht : Valued.v (-(g 1 0 / g 1 1)) ≤ 1 := by
    rw [Valuation.map_neg, Valuation.map_div, div_le_one₀ (Valued.v.pos_iff.mpr hd)]
    exact h
  let t : KPTameCompact.O F q := ⟨-(g 1 0 / g 1 1), (mem_integer F q _).mpr ht⟩
  refine ⟨KPStandardLocalRootLifts.integralLowerN F q t, ?_⟩
  simp [KPTameCompact.inclusion, KPLocalCube.integerInclusion,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.map_apply, KPStandardLocalRootLifts.integralLowerN,
    Matrix.GeneralLinearGroup.val_mk'', t]
  field_simp
  ring

theorem triangularize (g : KPLocalCover.LocalGL2 F (Sum.inr q)) :
    ∃ k : KPTameCompact.K0 F q, (g * KPTameCompact.inclusion F q k) 1 0 = 0 := by
  by_cases h : Valued.v (g 1 0) ≤ Valued.v (g 1 1)
  · exact triangularize_pivot F q g h
  · let W := KPStandardLocalRootLifts.integralW F q
    have entry (i j : Fin 2) : KPTameCompact.inclusion F q W i j =
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (q.adicCompletion F)) i j := by
      fin_cases i <;> fin_cases j <;>
        simp [W, KPTameCompact.inclusion, KPLocalCube.integerInclusion,
          Matrix.GeneralLinearGroup.map_apply, KPStandardLocalRootLifts.integralW]
    have hp : Valued.v ((g * KPTameCompact.inclusion F q W) 1 0) ≤
        Valued.v ((g * KPTameCompact.inclusion F q W) 1 1) := by
      simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry]
        using (le_of_not_ge h)
    obtain ⟨k, hk⟩ := triangularize_pivot F q (g * KPTameCompact.inclusion F q W) hp
    refine ⟨W * k, ?_⟩
    simpa only [map_mul, mul_assoc] using hk

theorem integral_ratio (b : KPRankOneInduction.upperBorel F q)
    (k : KPTameCompact.K0 F q)
    (hk : Matrix.ProjGenLinGroup.mk (KPTameCompact.inclusion F q k) = b.val) :
    KPLocalPrincipalSeries.localAbs (q.adicCompletion F)
      (KPRankOneInduction.borelRatio F q b) = 1 := by
  obtain ⟨A, hA, hu⟩ := b.property
  obtain ⟨u, he⟩ := (Matrix.ProjGenLinGroup.mk_eq_mk_iff
    (g₁ := KPTameCompact.inclusion F q k) (g₂ := A)).mp (hk.trans hA.symm)
  have hz : (KPTameCompact.inclusion F q k) 1 0 = 0 := by
    have he10 := congrArg (fun M : KPRankOneInduction.GL2 F q => M 1 0) he
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
      Fin.reduceEq, if_true, if_false, mul_zero, zero_add, add_zero, hu] at he10
    exact (mul_eq_zero.mp he10).resolve_right u.ne_zero
  have hki : k 1 0 = 0 := by
    apply Subtype.ext
    simpa [KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply] using hz
  have hdet : IsUnit (k 0 0 * k 1 1) := by
    simpa [Matrix.det_fin_two, hki] using k.det.isUnit
  have hva : ValuativeRel.valuation (q.adicCompletion F) ((k 0 0 : KPTameCompact.O F q) : q.adicCompletion F) = 1 := by
    exact (Valuation.integer.integers _).one_of_isUnit (isUnit_of_mul_isUnit_left hdet)
  have hvd : ValuativeRel.valuation (q.adicCompletion F) ((k 1 1 : KPTameCompact.O F q) : q.adicCompletion F) = 1 := by
    exact (Valuation.integer.integers _).one_of_isUnit (isUnit_of_mul_isUnit_right hdet)
  have hr := KPRankOneInduction.borelRatio_eq F q b (KPTameCompact.inclusion F q k) hk hz
  have hv : ValuativeRel.valuation (q.adicCompletion F)
      (KPRankOneInduction.borelRatio F q b : q.adicCompletion F) = 1 := by
    rw [hr, Valuation.map_div]
    simpa [KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply, hva, hvd]
  simp [KPLocalPrincipalSeries.localAbs, hv]

end
end DedekindZetaZeroFree.ActualFiniteBorel.IwasawaProof

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Cubic.CubeClassesAndCenterCoordinates
section







open scoped NumberField Valued commutatorElement
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ActualFiniteTorus

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

abbrev K := q.adicCompletion F
abbrev Cover := KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)

instance coverTopology : TopologicalSpace (Cover F ζ hζ q) :=
  KPPGLLocalCover.finiteTopology F ζ hζ q
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)

instance coverTopologicalGroup : IsTopologicalGroup (Cover F ζ hζ q) :=
  (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.1

instance localValuativeRel : ValuativeRel (K F q) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
instance localNonarchimedean : IsNonarchimedeanLocalField (K F q) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q

abbrev H := KPLocalSmoothRepresentation.Torus F ζ hζ q

abbrev D := KPLocalTorus.CubeClasses (K F q)ˣ

def ordinaryIota : rootsOfUnity 3 F →* ℂˣ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)

def ordinaryMu3 : rootsOfUnity 3 F →* rootsOfUnity 3 ℂ :=
  (ordinaryIota F ζ hζ).codRestrict (rootsOfUnity 3 ℂ) (fun e => by
    change ordinaryIota F ζ hζ e ^ 3 = 1
    rw [← map_pow]
    have he : e ^ 3 = 1 := Subtype.ext e.property
    rw [he, map_one])

def coordinate : H F ζ hζ q →* (K F q)ˣ :=
  (KPRankOneInduction.borelRatio F q).comp
    ((KPRankOneInduction.borelProjection F q
      (KPLocalSmoothRepresentation.projection F ζ hζ q)).comp
      (Subgroup.inclusion (KPRankOneInduction.coveredTorus_le_Borel F q
        (KPLocalSmoothRepresentation.projection F ζ hζ q))))

def normalWord (e : rootsOfUnity 3 F) (y : (K F q)ˣ) : Cover F ζ hζ q :=
  KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
    KPPGLLocalCover.A F ζ hζ (Sum.inr q) y

def sheet (h : H F ζ hζ q) : rootsOfUnity 3 F :=
  @dite _ (∃ e, (h : Cover F ζ hζ q) = normalWord F ζ hζ q e (coordinate F ζ hζ q h))
    (Classical.propDecidable _) (fun he => Classical.choose he) (fun _ => 1)

local instance : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
  KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
private lemma normalWord_projection (e : rootsOfUnity 3 F) (y : (K F q)ˣ) :
  KPLocalSmoothRepresentation.projection F ζ hζ q (normalWord F ζ hζ q e y) =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (K F q) y 1) := by
  rw [normalWord, map_mul]
  have hz : KPLocalSmoothRepresentation.projection F ζ hζ q
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) = 1 := by
    change KPLocalSmoothRepresentation.ordinaryPGLMap F q
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e)) = 1
    have hk := KPPGLLocalCover.range_centralInjection_eq_ker_projection F ζ hζ (Sum.inr q)
    have hh : KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) = 1 := by
      have hh : KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e ∈
        (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).ker := by rw [← hk]; exact ⟨e, rfl⟩
      exact hh
    rw [hh, map_one]
  rw [hz, one_mul]
  rfl
private lemma normalWord_mem (e : rootsOfUnity 3 F) (y : (K F q)ˣ) :
  normalWord F ζ hζ q e y ∈ H F ζ hζ q := by
  change KPLocalSmoothRepresentation.projection F ζ hζ q _ ∈ KPRankOneInduction.diagonalTorus F q
  refine ⟨KubotaRankTwo.d (K F q) y 1, (normalWord_projection F ζ hζ q e y).symm, ?_, ?_⟩ <;>
    simp [KubotaRankTwo.d]
private lemma normalWord_coordinate (e : rootsOfUnity 3 F) (y : (K F q)ˣ) (h : H F ζ hζ q)
  (hh : (h : Cover F ζ hζ q) = normalWord F ζ hζ q e y) : coordinate F ζ hζ q h = y := by
  apply Units.ext
  change (KPRankOneInduction.borelRatio F q _ : K F q) = (y : K F q)
  rw [KPRankOneInduction.borelRatio_eq _ _ _ (KubotaRankTwo.d (K F q) y 1)]
  · simp [KubotaRankTwo.d]
  · change Matrix.ProjGenLinGroup.mk _ = KPLocalSmoothRepresentation.projection F ζ hζ q h
    rw [hh, normalWord_projection]
  · simp [KubotaRankTwo.d]
private lemma ordinaryPGLMap_injective : Function.Injective (KPLocalSmoothRepresentation.ordinaryPGLMap F q) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  induction x using QuotientGroup.induction_on with | _ g =>
    change Matrix.ProjGenLinGroup.mk g = 1 at hx
    apply (QuotientGroup.eq_one_iff g).mpr
    have hg := Matrix.ProjGenLinGroup.mk_eq_one.mp hx
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
    exact hg
private lemma normalWord_exists (h : H F ζ hζ q) :
    ∃ e, (h : Cover F ζ hζ q) = normalWord F ζ hζ q e (coordinate F ζ hζ q h) := by
  obtain ⟨A, hA, h10, h01⟩ := h.property
  have h11 : A 1 1 ≠ 0 := by
    have hd := Matrix.GeneralLinearGroup.det_ne_zero A
    rw [Matrix.det_fin_two] at hd
    simp only [h10, mul_zero, sub_zero] at hd
    exact (mul_ne_zero_iff.mp hd).2
  have hy : (coordinate F ζ hζ q h : K F q) = A 0 0 / A 1 1 := by
    apply KPRankOneInduction.borelRatio_eq F q _ A hA h10
  have hmat : KubotaRankTwo.d (K F q) (coordinate F ζ hζ q h) 1 *
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (A 1 1) h11) = A := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply, h10, h01, hy, h11]
  have hp : KPLocalSmoothRepresentation.projection F ζ hζ q
      (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (coordinate F ζ hζ q h)) =
      KPLocalSmoothRepresentation.projection F ζ hζ q h := by
    change Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (K F q) (coordinate F ζ hζ q h) 1) = _
    rw [← hA]
    exact (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr ⟨Units.mk0 (A 1 1) h11, hmat⟩
  have hk : (h : Cover F ζ hζ q) *
      (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (coordinate F ζ hζ q h))⁻¹ ∈
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).ker := by
    apply ordinaryPGLMap_injective F q
    change KPLocalSmoothRepresentation.projection F ζ hζ q _ =
      KPLocalSmoothRepresentation.ordinaryPGLMap F q 1
    rw [map_mul, map_inv, hp, mul_inv_cancel, map_one]
  rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection] at hk
  obtain ⟨e, he⟩ := hk
  refine ⟨e, ?_⟩
  rw [normalWord, he]
  simp
private lemma borelRatio_continuous : Continuous (KPRankOneInduction.borelRatio F q) := by
  let f := (KPRankOneInduction.upperBorel F q : Set (KPRankOneInduction.PGL2 F q)).restrictPreimage
    (Matrix.ProjGenLinGroup.mk : KPRankOneInduction.GL2 F q → KPRankOneInduction.PGL2 F q)
  have hq : Topology.IsQuotientMap f :=
    (QuotientGroup.isOpenQuotientMap_mk.restrictPreimage _).isQuotientMap
  apply hq.continuous_iff.mpr
  have hupper (a : {a : KPRankOneInduction.GL2 F q | Matrix.ProjGenLinGroup.mk a ∈ KPRankOneInduction.upperBorel F q}) :
      (a : KPRankOneInduction.GL2 F q) 1 0 = 0 := by
    obtain ⟨B, hB, h10⟩ := a.property
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hB
    have hh := congrArg (fun g : KPRankOneInduction.GL2 F q => g 1 0) hu
    simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply] at hh
    simp at hh
    rw [← hh, h10, zero_mul]
  have hdiag (a : {a : KPRankOneInduction.GL2 F q | Matrix.ProjGenLinGroup.mk a ∈ KPRankOneInduction.upperBorel F q}) :
      (a : KPRankOneInduction.GL2 F q) 0 0 ≠ 0 ∧ (a : KPRankOneInduction.GL2 F q) 1 1 ≠ 0 := by
    have hd := Matrix.GeneralLinearGroup.det_ne_zero (a : KPRankOneInduction.GL2 F q)
    rw [Matrix.det_fin_two] at hd
    simp only [hupper a, mul_zero, sub_zero] at hd
    exact mul_ne_zero_iff.mp hd
  have hval : ∀ a, ((KPRankOneInduction.borelRatio F q) (f a) : K F q) =
      (a : KPRankOneInduction.GL2 F q) 0 0 / (a : KPRankOneInduction.GL2 F q) 1 1 := by
    intro a
    exact KPRankOneInduction.borelRatio_eq F q (f a) a rfl (hupper a)
  have hentry (i j : Fin 2) : Continuous (fun a : {a : KPRankOneInduction.GL2 F q | Matrix.ProjGenLinGroup.mk a ∈ KPRankOneInduction.upperBorel F q} =>
      (a : KPRankOneInduction.GL2 F q) i j) :=
    (continuous_apply_apply i j).comp
      ((Units.continuous_val : Continuous (fun A : KPRankOneInduction.GL2 F q => (A : Matrix (Fin 2) (Fin 2) (K F q)))).comp continuous_subtype_val)
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun a => ((KPRankOneInduction.borelRatio F q) (f a) : K F q))
    simp_rw [hval]
    exact (hentry 0 0).div (hentry 1 1) (fun a => (hdiag a).2)
  · change Continuous (fun a => (((KPRankOneInduction.borelRatio F q) (f a))⁻¹ : K F q))
    simp_rw [hval, inv_div]
    exact (hentry 1 1).div (hentry 0 0) (fun a => (hdiag a).1)
private lemma normalWord_coordinateinate_cont : Continuous (coordinate F ζ hζ q) := by
  have hpgl : Continuous (KPLocalSmoothRepresentation.ordinaryPGLMap F q) := by
    apply (QuotientGroup.isQuotientMap_mk (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))).continuous_iff.mpr
    exact QuotientGroup.continuous_mk
  have hp : Continuous (KPLocalSmoothRepresentation.projection F ζ hζ q) :=
    hpgl.comp (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.2.1.continuous
  apply (borelRatio_continuous F q).comp
  exact (hp.comp continuous_subtype_val).subtype_mk _

theorem actual_torus_normal_form :
    (∀ e y, normalWord F ζ hζ q e y ∈ H F ζ hζ q) ∧
    (∀ h : H F ζ hζ q, ∃! p : rootsOfUnity 3 F × (K F q)ˣ,
      (h : Cover F ζ hζ q) = normalWord F ζ hζ q p.1 p.2) ∧
    (∀ h : H F ζ hζ q,
      (h : Cover F ζ hζ q) =
        normalWord F ζ hζ q (sheet F ζ hζ q h) (coordinate F ζ hζ q h)) ∧
    Continuous (coordinate F ζ hζ q) ∧
    Function.Surjective (coordinate F ζ hζ q) ∧
    (∀ h : H F ζ hζ q, coordinate F ζ hζ q h = 1 ↔
      ∃ e, (h : Cover F ζ hζ q) = KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) ∧
    (∀ (e : rootsOfUnity 3 F) (y : (K F q)ˣ) (h : H F ζ hζ q),
      (h : Cover F ζ hζ q) = normalWord F ζ hζ q e y →
      coordinate F ζ hζ q h = y ∧ sheet F ζ hζ q h = e) := by
  classical
  have hsheet (h : H F ζ hζ q) : (h : Cover F ζ hζ q) =
      normalWord F ζ hζ q (sheet F ζ hζ q h) (coordinate F ζ hζ q h) := by
    unfold sheet
    rw [dif_pos (normalWord_exists F ζ hζ q h)]
    exact Classical.choose_spec (normalWord_exists F ζ hζ q h)
  have hcoeff (e f : rootsOfUnity 3 F) (y : (K F q)ˣ) :
      normalWord F ζ hζ q e y = normalWord F ζ hζ q f y → e = f := by
    intro hh
    apply KPPGLLocalCover.centralInjection_injective F ζ hζ (Sum.inr q)
    exact mul_right_cancel hh
  refine ⟨normalWord_mem F ζ hζ q, ?_, hsheet, normalWord_coordinateinate_cont F ζ hζ q, ?_, ?_, ?_⟩
  · intro h
    refine ⟨(sheet F ζ hζ q h, coordinate F ζ hζ q h), hsheet h, ?_⟩
    intro p hp
    have hy := normalWord_coordinate F ζ hζ q p.1 p.2 h hp
    apply Prod.ext
    · apply hcoeff p.1 (sheet F ζ hζ q h) p.2
      exact hp.symm.trans (by simpa [hy] using hsheet h)
    · exact hy.symm
  · intro y
    exact ⟨⟨normalWord F ζ hζ q 1 y, normalWord_mem F ζ hζ q 1 y⟩,
      normalWord_coordinate F ζ hζ q 1 y _ rfl⟩
  · intro h
    constructor
    · intro hy
      refine ⟨sheet F ζ hζ q h, ?_⟩
      simpa [normalWord, hy, KPPGLLocalCover.A, KPStandardLocalRootLifts.A_one] using hsheet h
    · rintro ⟨e, he⟩
      apply normalWord_coordinate F ζ hζ q e 1 h
      simpa [normalWord, KPPGLLocalCover.A, KPStandardLocalRootLifts.A_one] using he
  · intro e y h hh
    have hy := normalWord_coordinate F ζ hζ q e y h hh
    refine ⟨hy, ?_⟩
    apply hcoeff (sheet F ζ hζ q h) e y
    exact (by simpa [hy] using (hsheet h).symm.trans hh)

def torusLift (y : (K F q)ˣ) : H F ζ hζ q :=
  ⟨normalWord F ζ hζ q 1 y, (actual_torus_normal_form F ζ hζ q).1 1 y⟩

def central : rootsOfUnity 3 F →* H F ζ hζ q :=
  (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)).codRestrict (H F ζ hζ q)
    (fun e => by
      have hm := (actual_torus_normal_form F ζ hζ q).1 e 1
      simpa [normalWord, KPPGLLocalCover.A, KPStandardLocalRootLifts.A_one] using hm)

def π : H F ζ hζ q →* D F q :=
  (QuotientGroup.mk' (CubicCharacters.cubes (K F q)ˣ)).comp (coordinate F ζ hζ q)

def arithmeticPairing : D F q →* (D F q →* rootsOfUnity 3 F) := by
  exact KPHilbert.finiteThreePairing F ζ hζ q

def pairing : D F q →* (D F q →* rootsOfUnity 3 ℂ) where
  toFun d := (ordinaryMu3 F ζ hζ).comp (arithmeticPairing F ζ hζ q d)
  map_one' := by
    apply MonoidHom.ext
    intro d
    change ordinaryMu3 F ζ hζ (arithmeticPairing F ζ hζ q 1 d) = 1
    rw [map_one]
    change ordinaryMu3 F ζ hζ 1 = 1
    exact map_one _
  map_mul' x y := by
    apply MonoidHom.ext
    intro d
    change ordinaryMu3 F ζ hζ (arithmeticPairing F ζ hζ q (x * y) d) =
      ordinaryMu3 F ζ hζ (arithmeticPairing F ζ hζ q x d) *
      ordinaryMu3 F ζ hζ (arithmeticPairing F ζ hζ q y d)
    rw [map_mul]
    change ordinaryMu3 F ζ hζ (arithmeticPairing F ζ hζ q x d * arithmeticPairing F ζ hζ q y d) = _
    exact map_mul _ _ _

private lemma z_comm (e : rootsOfUnity 3 F) (g : Cover F ζ hζ q) :
    Commute (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) g := by
  exact (Subgroup.mem_center_iff.mp (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨e, rfl⟩) g).symm
private lemma A_commutator (x y : (K F q)ˣ) :
    ⁅KPPGLLocalCover.A F ζ hζ (Sum.inr q) x, KPPGLLocalCover.A F ζ hζ (Sum.inr q) y⁆ =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (KPHilbert.B3 F ζ hζ (Sum.inr q) x y) := by
  let b := KPHilbert.B3 F ζ hζ (Sum.inr q) x y
  have hb : b ^ 3 = 1 := Subtype.ext b.property
  have hrev : KPHilbert.B3 F ζ hζ (Sum.inr q) y x = b⁻¹ :=
    (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1 y x
  have hh : b * (b⁻¹)^2 = b^2 := by
    have hh' : b^2 = b⁻¹ := (eq_inv_iff_mul_eq_one.mpr (by simpa [pow_succ] using hb))
    calc
      b * (b⁻¹)^2 = b * (b^2)⁻¹ := by rw [inv_pow]
      _ = b * b := by rw [hh', inv_inv]
      _ = b^2 := (pow_two b).symm
  have hab : KPPGLLocalCover.A F ζ hζ (Sum.inr q) x * KPPGLLocalCover.A F ζ hζ (Sum.inr q) y =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) b *
      (KPPGLLocalCover.A F ζ hζ (Sum.inr q) y * KPPGLLocalCover.A F ζ hζ (Sum.inr q) x) := by
    rw [KPPGLLocalCover.A_mul, KPPGLLocalCover.A_mul, hrev, ← mul_assoc, ← map_mul, hh, mul_comm x y]
  rw [commutatorElement_def, hab]
  group
  rfl
private lemma word_commutator (e f : rootsOfUnity 3 F) (x y : (K F q)ˣ) :
    ⁅normalWord F ζ hζ q e x, normalWord F ζ hζ q f y⁆ =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (KPHilbert.B3 F ζ hζ (Sum.inr q) x y) := by
  let a := KPPGLLocalCover.A F ζ hζ (Sum.inr q) x
  let b := KPPGLLocalCover.A F ζ hζ (Sum.inr q) y
  let z := KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e
  let w := KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) f
  have hza : Commute z a := z_comm F ζ hζ q e a
  have hzb : Commute z b := z_comm F ζ hζ q e b
  have hwa : Commute w a := z_comm F ζ hζ q f a
  have hwz : Commute w z := z_comm F ζ hζ q f z
  change ⁅z * a, w * b⁆ = _
  rw [commutatorElement_mul_left_eq_conj_mul, ((z_comm F ζ hζ q e w).mul_right hzb).commutator_eq]
  rw [commutatorElement_mul_right_eq_mul_conj, hwa.symm.commutator_eq, one_mul,
    A_commutator F ζ hζ q]
  change z * (w * _ * w⁻¹) * z⁻¹ * 1 = _
  rw [(z_comm F ζ hζ q f _).eq]
  change z * (_ * w * w⁻¹) * z⁻¹ * 1 = _
  simp only [mul_inv_cancel_right, mul_one]
  rw [(z_comm F ζ hζ q e _).eq]
  change _ * z * z⁻¹ = _
  simp

private lemma ordinary_inj : Function.Injective (ordinaryMu3 F ζ hζ) := by
  intro a b hab
  apply Subtype.ext
  have he := KPLocalCover.coefficientEmbedding_injective F ζ hζ (congrArg (fun z : rootsOfUnity 3 ℂ => (z : ℂˣ)) hab)
  exact congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ)) he
private lemma ordinary_bij : Function.Bijective (ordinaryMu3 F ζ hζ) := by
  apply (Nat.bijective_iff_injective_and_card _).2
  refine ⟨ordinary_inj F ζ hζ, ?_⟩
  obtain ⟨z, hz⟩ := KPHilbert.rootsThree F ζ hζ
  have hf : IsPrimitiveRoot z 3 := (mem_primitiveRoots (by decide)).mp hz
  rw [hf.card_rootsOfUnity]
  symm
  exact (Complex.isPrimitiveRoot_exp 3 (by decide)).card_rootsOfUnity
private lemma pairing_bijective : Function.Bijective (pairing F ζ hζ q) := by
  letI : Finite (ClassFieldTheory.PowerClassGroup (K F q) 3) := ClassFieldTheory.powerClassGroup_finite (K F q) 3 (by norm_num)
  let B := ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 3 (KPHilbert.rootsThree F ζ hζ) q
  have hmu : (primitiveRoots 3 (K F q)).Nonempty := by
    obtain ⟨z, hz⟩ := KPHilbert.rootsThree F ζ hζ
    exact ⟨algebraMap F (K F q) z, (mem_primitiveRoots (by decide)).2 (((mem_primitiveRoots (by decide)).1 hz).map_of_injective (algebraMap F (K F q)).injective)⟩
  have hB := (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 3 (KPHilbert.rootsThree F ζ hζ) q).2.2.1.bijective
    hmu
  let e := MulEquiv.ofBijective (ordinaryMu3 F ζ hζ) (ordinary_bij F ζ hζ)
  let f := (KPHilbert.finiteRootsThree F ζ hζ q).symm.trans e
  let g := (MulEquiv.inv (rootsOfUnity 3 (K F q))).trans f
  have hp : ∀ d, pairing F ζ hζ q d = g.toMonoidHom.comp (B d) := by
    intro d
    apply MonoidHom.ext
    intro d'
    rfl
  constructor
  · intro a b hab
    apply hB.1
    apply MonoidHom.ext
    intro d
    apply g.injective
    exact congrArg (fun h : D F q →* rootsOfUnity 3 ℂ => h d) hab
  · intro h
    obtain ⟨d, hd⟩ := hB.2 (g.symm.toMonoidHom.comp h)
    refine ⟨d, ?_⟩
    apply (hp d).trans
    apply MonoidHom.ext
    intro d'
    change g (B d d') = h d'
    have hd' := congrArg (fun k : ClassFieldTheory.PowerClassGroup (K F q) 3 →* rootsOfUnity 3 (K F q) => k d') hd
    change B d d' = g.symm (h d') at hd'
    rw [hd']
    exact g.apply_symm_apply (h d')

theorem actual_cube_quotient_pairing :
    Finite (D F q) ∧ Function.Surjective (π F ζ hζ q) ∧
    (∀ d : D F q, pairing F ζ hζ q d d = 1) ∧
    Function.Bijective (pairing F ζ hζ q) ∧
    (∀ x y : (K F q)ˣ,
      ⁅torusLift F ζ hζ q x, torusLift F ζ hζ q y⁆ =
        central F ζ hζ q (KPHilbert.B3 F ζ hζ (Sum.inr q) x y)) ∧
    (∀ x y : H F ζ hζ q,
      ⁅x, y⁆ = central F ζ hζ q (KPHilbert.B3 F ζ hζ (Sum.inr q)
        (coordinate F ζ hζ q x) (coordinate F ζ hζ q y))) ∧
    (∀ x y : H F ζ hζ q, Commute x y ↔
      pairing F ζ hζ q (π F ζ hζ q x) (π F ζ hζ q y) = 1) ∧
    (∀ x y : H F ζ hζ q,
      (pairing F ζ hζ q (π F ζ hζ q x) (π F ζ hζ q y) : ℂˣ) =
        ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q)
          (coordinate F ζ hζ q x) (coordinate F ζ hζ q y))) := by
  classical
  have hs : Function.Surjective (π F ζ hζ q) := by
    intro d
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (CubicCharacters.cubes (K F q)ˣ) d
    refine ⟨torusLift F ζ hζ q y, ?_⟩
    have hc := (actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 1 y (torusLift F ζ hζ q y) rfl
    change QuotientGroup.mk' _ (coordinate F ζ hζ q (torusLift F ζ hζ q y)) = d
    rw [hc.1]
    exact hy
  have hv (x y : H F ζ hζ q) :
      (pairing F ζ hζ q (π F ζ hζ q x) (π F ζ hζ q y) : ℂˣ) =
        ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q)
          (coordinate F ζ hζ q x) (coordinate F ζ hζ q y)) := by
    rw [KPHilbert.B3_canonical]
    rfl
  have hcomm (x y : H F ζ hζ q) : ⁅x, y⁆ = central F ζ hζ q
      (KPHilbert.B3 F ζ hζ (Sum.inr q) (coordinate F ζ hζ q x) (coordinate F ζ hζ q y)) := by
    apply Subtype.ext
    change ⁅(x : Cover F ζ hζ q), (y : Cover F ζ hζ q)⁆ = _
    rw [(actual_torus_normal_form F ζ hζ q).2.2.1 x,
      (actual_torus_normal_form F ζ hζ q).2.2.1 y]
    exact word_commutator F ζ hζ q _ _ _ _
  refine ⟨ClassFieldTheory.powerClassGroup_finite (K F q) 3 (by norm_num), hs, ?_,
    pairing_bijective F ζ hζ q, ?_, hcomm, ?_, hv⟩
  · intro d
    obtain ⟨x, rfl⟩ := hs d
    apply Subtype.ext
    rw [hv, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 _ |>.1, map_one]
    rfl
  · intro x y
    have hx := (actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 1 x (torusLift F ζ hζ q x) rfl
    have hy := (actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 1 y (torusLift F ζ hζ q y) rfl
    simpa [hx.1, hy.1] using hcomm (torusLift F ζ hζ q x) (torusLift F ζ hζ q y)
  · intro x y
    rw [← commutatorElement_eq_one_iff_commute, hcomm]
    have hi : Function.Injective (central F ζ hζ q) := by
      intro a b hab
      exact KPPGLLocalCover.centralInjection_injective F ζ hζ (Sum.inr q) (congrArg Subtype.val hab)
    have hz (b : rootsOfUnity 3 F) : central F ζ hζ q b = 1 ↔ b = 1 :=
      ⟨fun h => hi (h.trans (map_one _).symm), fun h => h ▸ map_one _⟩
    rw [hz]
    have hp : pairing F ζ hζ q (π F ζ hζ q x) (π F ζ hζ q y) =
        ordinaryMu3 F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q)
          (coordinate F ζ hζ q x) (coordinate F ζ hζ q y)) := by
      apply Subtype.ext
      exact hv x y
    rw [hp]
    exact ⟨fun h => h ▸ map_one _, fun h => (ordinary_inj F ζ hζ) (h.trans (map_one _).symm)⟩

def finiteCubeClasses : Finite (D F q) :=
  (actual_cube_quotient_pairing F ζ hζ q).1

abbrev C := Subgroup.center (H F ζ hζ q)

theorem actual_center_cube_normal_form :
    (π F ζ hζ q).ker = C F ζ hζ q ∧
    IsOpen (C F ζ hζ q : Set (H F ζ hζ q)) ∧
    (∀ e, central F ζ hζ q e ∈ C F ζ hζ q) ∧
    (∀ y : (K F q)ˣ, torusLift F ζ hζ q (y ^ 3) ∈ C F ζ hζ q) ∧
    (∀ c : C F ζ hζ q, ∃! p : rootsOfUnity 3 F × CubicCharacters.cubes (K F q)ˣ,
      (c : H F ζ hζ q) = central F ζ hζ q p.1 * torusLift F ζ hζ q p.2) ∧
    (torusLift F ζ hζ q (1 ^ 3) = 1 ∧
      ∀ x y : (K F q)ˣ, torusLift F ζ hζ q ((x * y) ^ 3) =
        torusLift F ζ hζ q (x ^ 3) * torusLift F ζ hζ q (y ^ 3)) := by
  classical
  have hc := actual_cube_quotient_pairing F ζ hζ q
  have hn := actual_torus_normal_form F ζ hζ q
  have hker : (π F ζ hζ q).ker = C F ζ hζ q := by
    apply Subgroup.ext
    intro x
    change π F ζ hζ q x = 1 ↔ x ∈ Subgroup.center (H F ζ hζ q)
    rw [Subgroup.mem_center_iff]
    constructor
    · intro hx y
      exact ((hc.2.2.2.2.2.2.1 x y).2 (by rw [hx, map_one]; rfl)).eq.symm
    · intro hx
      apply hc.2.2.2.1.1
      apply MonoidHom.ext
      intro d
      obtain ⟨y, rfl⟩ := hc.2.1 d
      have hcomm : Commute x y := (hx y).symm
      have hp1 : pairing F ζ hζ q 1 (π F ζ hζ q y) = 1 := by
        rw [map_one]; rfl
      exact ((hc.2.2.2.2.2.2.1 x y).1 hcomm).trans hp1.symm
  have hcoord (e : rootsOfUnity 3 F) (y : (K F q)ˣ) :
      coordinate F ζ hζ q (central F ζ hζ q e * torusLift F ζ hζ q y) = y := by
    apply (hn.2.2.2.2.2.2 e y _ ?_).1
    simp [central, torusLift, normalWord]
  have hcube (y : (K F q)ˣ) : torusLift F ζ hζ q (y ^ 3) ∈ C F ζ hζ q := by
    rw [← hker]
    change QuotientGroup.mk' _ (coordinate F ζ hζ q (torusLift F ζ hζ q (y^3))) = 1
    have hy := (hn.2.2.2.2.2.2 1 (y^3) (torusLift F ζ hζ q (y^3)) rfl).1
    rw [hy]
    exact (QuotientGroup.eq_one_iff (y^3)).mpr ⟨y, rfl⟩
  have hcen (e : rootsOfUnity 3 F) : central F ζ hζ q e ∈ C F ζ hζ q := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    exact (z_comm F ζ hζ q e g).eq.symm
  refine ⟨hker, ?_, hcen, hcube, ?_, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range
        (K F q) 3 (by norm_num)
    letI : FiniteDimensional (K F q) (E : IntermediateField (K F q) (SeparableClosure (K F q))) := E.finiteDimensional
    letI : IsGalois (K F q) (E : IntermediateField (K F q) (SeparableClosure (K F q))) := E.isGalois
    have hopen : IsOpen (CubicCharacters.cubes (K F q)ˣ : Set (K F q)ˣ) :=
      Subgroup.isOpen_mono hE (LocalClassFieldTheory.localNormSubgroup_isOpen (K F q)
        (E : IntermediateField (K F q) (SeparableClosure (K F q))))
    rw [← hker]
    have heq : ((π F ζ hζ q).ker : Set (H F ζ hζ q)) =
        coordinate F ζ hζ q ⁻¹' (CubicCharacters.cubes (K F q)ˣ : Set (K F q)ˣ) := by
      ext x
      exact QuotientGroup.eq_one_iff (coordinate F ζ hζ q x)
    rw [heq]
    exact hopen.preimage hn.2.2.2.1
  · intro c
    let y := coordinate F ζ hζ q (c : H F ζ hζ q)
    have hy : y ∈ CubicCharacters.cubes (K F q)ˣ := by
      have hk : (c : H F ζ hζ q) ∈ (π F ζ hζ q).ker := by rw [hker]; exact c.property
      exact (QuotientGroup.eq_one_iff y).mp hk
    let e := sheet F ζ hζ q (c : H F ζ hζ q)
    have hword : (c : H F ζ hζ q) = central F ζ hζ q e * torusLift F ζ hζ q y := by
      apply Subtype.ext
      simpa [central, torusLift, normalWord, e, y] using hn.2.2.1 (c : H F ζ hζ q)
    refine ⟨(e, ⟨y, hy⟩), hword, ?_⟩
    intro p hp
    have hpy : (p.2 : (K F q)ˣ) = y := by
      have hh := congrArg (coordinate F ζ hζ q) hp
      rw [hcoord] at hh
      exact hh.symm
    apply Prod.ext
    · have hn1 := (hn.2.2.2.2.2.2 p.1 p.2 (c : H F ζ hζ q) ?_).2
      · exact hn1.symm
      · simpa [central, torusLift, normalWord] using congrArg Subtype.val hp
    · exact Subtype.ext hpy
  · apply Subtype.ext
    simp [torusLift, normalWord, KPPGLLocalCover.A, KPStandardLocalRootLifts.A_one]
  · intro x y
    apply Subtype.ext
    change normalWord F ζ hζ q 1 ((x*y)^3) =
      normalWord F ζ hζ q 1 (x^3) * normalWord F ζ hζ q 1 (y^3)
    simp only [normalWord, map_one, one_mul]
    rw [KPPGLLocalCover.A_mul, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1 x (y^3) |>.1,
      one_pow, map_one, one_mul, mul_pow]

def centerInjection : rootsOfUnity 3 F →* C F ζ hζ q :=
  (central F ζ hζ q).codRestrict (C F ζ hζ q)
    (actual_center_cube_normal_form F ζ hζ q).2.2.1

def cubeLift : (K F q)ˣ →* C F ζ hζ q where
  toFun y := ⟨torusLift F ζ hζ q (y ^ 3),
    (actual_center_cube_normal_form F ζ hζ q).2.2.2.1 y⟩
  map_one' := Subtype.ext (actual_center_cube_normal_form F ζ hζ q).2.2.2.2.2.1
  map_mul' x y := Subtype.ext ((actual_center_cube_normal_form F ζ hζ q).2.2.2.2.2.2 x y)

end
end DedekindZetaZeroFree.ActualFiniteTorus

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.PGLCentralTransitions
section






namespace DedekindZetaZeroFree.KPWildCompactProjectorKirillov.ClopenGluing

open scoped NumberField Topology
open NumberField IsDedekindDomain

noncomputable section

theorem ordinaryPGLMap_injective
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    Function.Injective (KPLocalSmoothRepresentation.ordinaryPGLMap F v) := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr v)
  letI : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr v)) :=
    @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr v))
      (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr v))
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  induction g using QuotientGroup.induction_on with
  | _ a =>
    apply (QuotientGroup.eq_one_iff _).mpr
    have ha : a ∈ Subgroup.center (KPLocalCover.LocalGL2 F (Sum.inr v)) :=
      Matrix.ProjGenLinGroup.mk_eq_one.mp hg
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at ha
    exact ha

end
end DedekindZetaZeroFree.KPWildCompactProjectorKirillov.ClopenGluing

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Cubic.CenterCharacterPolarization
section






open scoped NumberField commutatorElement
open NumberField IsDedekindDomain ValuativeRel

namespace DedekindZetaZeroFree.ActualFiniteTorus

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

def normUnit (y : (K F q)ˣ) : ℂˣ :=
  Units.mk0 (KPLocalPrincipalSeries.normPower (K F q) y (1 / 6))
    (Complex.exp_ne_zero _)

def rawCenterValue (c : C F ζ hζ q) : ℂˣ :=
  ordinaryIota F ζ hζ (sheet F ζ hζ q c) *
    normUnit F q (coordinate F ζ hζ q c)

def commutatorCenter (x y : H F ζ hζ q) : C F ζ hζ q :=
  ⟨⁅x, y⁆, by
    rw [(actual_cube_quotient_pairing F ζ hζ q).2.2.2.2.2.1]
    exact (actual_center_cube_normal_form F ζ hζ q).2.2.1 _⟩

private theorem center_word (e : rootsOfUnity 3 F) (y : (K F q)ˣ) :
    ((centerInjection F ζ hζ q e * cubeLift F ζ hζ q y : C F ζ hζ q) : Cover F ζ hζ q) =
      normalWord F ζ hζ q e (y ^ 3) := by
  simp [centerInjection, cubeLift, central, torusLift, normalWord]
private theorem center_coords (e : rootsOfUnity 3 F) (y : (K F q)ˣ) :
    coordinate F ζ hζ q (centerInjection F ζ hζ q e * cubeLift F ζ hζ q y) = y ^ 3 ∧
    sheet F ζ hζ q (centerInjection F ζ hζ q e * cubeLift F ζ hζ q y) = e := by
  exact (actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 e (y ^ 3) _ (center_word F ζ hζ q e y)
private theorem value_word (e : rootsOfUnity 3 F) (y : (K F q)ˣ) :
    rawCenterValue F ζ hζ q (centerInjection F ζ hζ q e * cubeLift F ζ hζ q y) =
      ordinaryIota F ζ hζ e * normUnit F q (y ^ 3) := by
  rcases center_coords F ζ hζ q e y with ⟨hc, hs⟩
  simp only [rawCenterValue, Subgroup.coe_mul, hc, hs]
private theorem center_decomp (c : C F ζ hζ q) :
    ∃ (e : rootsOfUnity 3 F) (y : (K F q)ˣ),
      c = centerInjection F ζ hζ q e * cubeLift F ζ hζ q y := by
  obtain ⟨⟨e, v⟩, hv, _⟩ := (actual_center_cube_normal_form F ζ hζ q).2.2.2.2.1 c
  obtain ⟨y, hy⟩ := v.property
  refine ⟨e, y, ?_⟩
  apply Subtype.ext
  change y ^ 3 = (v : (K F q)ˣ) at hy
  change (c : H F ζ hζ q) = central F ζ hζ q e * torusLift F ζ hζ q (y ^ 3)
  rw [hy]
  exact hv
private theorem normUnit_one : normUnit F q 1 = 1 := by
  apply Units.ext
  simp [normUnit, KPLocalPrincipalSeries.normPower, KPLocalPrincipalSeries.localAbs_one]
private theorem normUnit_mul (x y : (K F q)ˣ) :
    normUnit F q (x * y) = normUnit F q x * normUnit F q y := by
  apply Units.ext
  simp [normUnit, KPLocalPrincipalSeries.normPower, KPLocalPrincipalSeries.localAbs_mul,
    Real.log_mul (ne_of_gt (KPLocalPrincipalSeries.localAbs_pos (K F q) x))
      (ne_of_gt (KPLocalPrincipalSeries.localAbs_pos (K F q) y)), mul_add, Complex.exp_add]
private theorem value_one : rawCenterValue F ζ hζ q 1 = 1 := by
  have h := value_word F ζ hζ q 1 1
  simpa [normUnit_one] using h
private theorem value_mul (c d : C F ζ hζ q) :
    rawCenterValue F ζ hζ q (c * d) = rawCenterValue F ζ hζ q c * rawCenterValue F ζ hζ q d := by
  obtain ⟨e, x, rfl⟩ := center_decomp F ζ hζ q c
  obtain ⟨f, y, rfl⟩ := center_decomp F ζ hζ q d
  rw [show (centerInjection F ζ hζ q e * cubeLift F ζ hζ q x) *
      (centerInjection F ζ hζ q f * cubeLift F ζ hζ q y) =
      centerInjection F ζ hζ q (e * f) * cubeLift F ζ hζ q (x * y) by
        simp only [map_mul]; ac_rfl]
  rw [value_word, value_word, value_word, map_mul, mul_pow, normUnit_mul]
  ac_rfl
private theorem sheet_locallyConstant : IsLocallyConstant (sheet F ζ hζ q) := by
  letI : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr q)) :=
    @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))
      (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q))
  let p := KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
  let r : H F ζ hζ q → Cover F ζ hζ q := fun h =>
    (h : Cover F ζ hζ q) * (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (coordinate F ζ hζ q h))⁻¹
  have hr (h : H F ζ hζ q) : r h =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (sheet F ζ hζ q h) := by
    dsimp [r]
    rw [(actual_torus_normal_form F ζ hζ q).2.2.1 h]
    simp [normalWord]
  have hrmem (h : H F ζ hζ q) : r h ∈ p.ker := by
    rw [hr]
    change KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) _ ∈
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).ker
    rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]
    exact ⟨_, rfl⟩
  let r' : H F ζ hζ q → p.ker := fun h => ⟨r h, hrmem h⟩
  have hc : Continuous r' := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.mul
      (((KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.comp
        (actual_torus_normal_form F ζ hζ q).2.2.2.1).inv)
  letI : T2Space (Cover F ζ hζ q) :=
    (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
  haveI : Finite p.ker := by
    apply Finite.of_surjective
      (fun e : rootsOfUnity 3 F => (⟨KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e,
        by rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]; exact ⟨e, rfl⟩⟩ : p.ker))
    intro x
    have hx := x.property
    have hx : x.val ∈ (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)).range := by
      simpa only [KPPGLLocalCover.range_centralInjection_eq_ker_projection] using hx
    obtain ⟨e, he⟩ := hx
    exact ⟨e, Subtype.ext he⟩
  haveI : DiscreteTopology p.ker := inferInstance
  have hl := (IsLocallyConstant.iff_continuous r').mpr hc
  rw [IsLocallyConstant.iff_eventually_eq]
  intro h
  filter_upwards [hl.eventually_eq h] with x hx
  apply KPPGLLocalCover.centralInjection_injective F ζ hζ (Sum.inr q)
  simpa only [r', hr] using congrArg Subtype.val hx
private theorem normUnit_locallyConstant : IsLocallyConstant (normUnit F q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have hv := (ValuativeRel.valuation (K F q)).locally_const
    ((Valuation.ne_zero_iff _).mpr y.ne_zero)
  have hu := (Units.continuous_val (M := K F q)).continuousAt.preimage_mem_nhds hv
  filter_upwards [hu] with x hx
  change ValuativeRel.valuation (K F q) (x : K F q) =
    ValuativeRel.valuation (K F q) (y : K F q) at hx
  simp only [normUnit, KPLocalPrincipalSeries.normPower, KPLocalPrincipalSeries.localAbs, hx]
private theorem value_locallyConstant : IsLocallyConstant (rawCenterValue F ζ hζ q) := by
  exact ((sheet_locallyConstant F ζ hζ q).comp_continuous continuous_subtype_val).comp₂
    ((normUnit_locallyConstant F q).comp_continuous
      ((actual_torus_normal_form F ζ hζ q).2.2.2.1.comp continuous_subtype_val))
    (fun e n => ordinaryIota F ζ hζ e * n)
private theorem value_cube (y : (K F q)ˣ) :
    rawCenterValue F ζ hζ q (cubeLift F ζ hζ q y) = normUnit F q (y ^ 3) := by
  simpa using value_word F ζ hζ q 1 y
private theorem nonfaithful :
    ∃ c : C F ζ hζ q, c ≠ 1 ∧ rawCenterValue F ζ hζ q c = 1 := by
  refine ⟨cubeLift F ζ hζ q (-1), ?_, ?_⟩
  · intro he
    have hc := (center_coords F ζ hζ q 1 (-1)).1
    simp only [map_one, one_mul, he] at hc
    norm_num at hc
  · rw [value_cube]
    apply Units.ext
    simp [normUnit, KPLocalPrincipalSeries.normPower, KPLocalPrincipalSeries.localAbs]
private theorem exists_nonunitary_cube :
    ∃ y : (K F q)ˣ, ‖(rawCenterValue F ζ hζ q (cubeLift F ζ hζ q y) : ℂ)‖ < 1 := by
  let iso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (K F q)
  obtain ⟨π, hπ⟩ := ValuativeRel.valuation_surjective (iso.symm (WithZero.exp (-1 : ℤ)))
  have hn : π ≠ 0 := by
    intro hz
    have hz' := hπ
    rw [hz, map_zero] at hz'
    have h := congrArg iso hz'
    simp only [map_zero, iso.apply_symm_apply] at h
    exact WithZero.exp_ne_zero h.symm
  let y : (K F q)ˣ := Units.mk0 π hn
  have hy : iso (ValuativeRel.valuation (K F q) (y : K F q)) = WithZero.exp (-1 : ℤ) := by
    change iso (ValuativeRel.valuation (K F q) π) = _
    rw [hπ, iso.apply_symm_apply]
  have hq : 1 < (KPLocalPrincipalSeries.residueCardinality (K F q) : ℝ) := by
    change 1 < (Nat.card 𝓀[K F q] : ℝ)
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K F q]))
  have habs : KPLocalPrincipalSeries.localAbs (K F q) y =
      (KPLocalPrincipalSeries.residueCardinality (K F q) : ℝ)⁻¹ := by
    change _ ^ ((WithZero.log (iso (ValuativeRel.valuation (K F q) (y : K F q))) : ℤ) : ℝ) = _
    rw [hy, WithZero.log_exp]
    rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hp : KPLocalPrincipalSeries.localAbs (K F q) (y ^ 3) < 1 := by
    rw [KPLocalPrincipalSeriesNormWeights.absolute_pow _
      (KPLocalPrincipalSeries.localAbs_one (K F q))
      (KPLocalPrincipalSeries.localAbs_mul (K F q)), habs]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (by decide)
  refine ⟨y, ?_⟩
  rw [value_cube]
  change ‖Complex.exp ((1 / 6 : ℂ) *
    (Real.log (KPLocalPrincipalSeries.localAbs (K F q) (y ^ 3)) : ℂ))‖ < 1
  rw [Complex.norm_exp]
  apply Real.exp_lt_one_iff.mpr
  have hlog := Real.log_neg (KPLocalPrincipalSeries.localAbs_pos (K F q) (y ^ 3)) hp
  simpa using (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1 / 6) hlog)
private theorem not_inversion_invariant :
    ∃ y : (K F q)ˣ, rawCenterValue F ζ hζ q (cubeLift F ζ hζ q y) ≠
      rawCenterValue F ζ hζ q (cubeLift F ζ hζ q y⁻¹) := by
  obtain ⟨y, hy⟩ := exists_nonunitary_cube F ζ hζ q
  refine ⟨y, ?_⟩
  intro he
  have hm := value_mul F ζ hζ q (cubeLift F ζ hζ q y) (cubeLift F ζ hζ q y⁻¹)
  rw [← map_mul, mul_inv_cancel, map_one, value_one, ← he] at hm
  have hnorm := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) hm
  simp only [Units.val_one, norm_one, Units.val_mul, norm_mul] at hnorm
  have hn := norm_nonneg (rawCenterValue F ζ hζ q (cubeLift F ζ hζ q y) : ℂ)
  nlinarith

theorem prescribed_center_character :
    rawCenterValue F ζ hζ q 1 = 1 ∧
    (∀ c d : C F ζ hζ q, rawCenterValue F ζ hζ q (c * d) =
      rawCenterValue F ζ hζ q c * rawCenterValue F ζ hζ q d) ∧
    Continuous (rawCenterValue F ζ hζ q) ∧
    IsOpen {c : C F ζ hζ q | rawCenterValue F ζ hζ q c = 1} ∧
    (∀ (e : rootsOfUnity 3 F) (y : (K F q)ˣ),
      (rawCenterValue F ζ hζ q (centerInjection F ζ hζ q e * cubeLift F ζ hζ q y) : ℂ) =
        (ordinaryIota F ζ hζ e : ℂ) *
          KPLocalPrincipalSeries.normPower (K F q) (y ^ 3) (1 / 6)) ∧
    (∃ c : C F ζ hζ q, ‖(rawCenterValue F ζ hζ q c : ℂ)‖ ≠ 1) ∧
    (∃ c : C F ζ hζ q, c ≠ 1 ∧ rawCenterValue F ζ hζ q c = 1) ∧
    (∃ y : (K F q)ˣ, rawCenterValue F ζ hζ q (cubeLift F ζ hζ q y) ≠
      rawCenterValue F ζ hζ q (cubeLift F ζ hζ q y⁻¹)) := by
  refine ⟨value_one F ζ hζ q, value_mul F ζ hζ q,
    (value_locallyConstant F ζ hζ q).continuous,
    (value_locallyConstant F ζ hζ q).isOpen_fiber 1, ?_, ?_,
    nonfaithful F ζ hζ q, not_inversion_invariant F ζ hζ q⟩
  · intro e y
    exact congrArg Units.val (value_word F ζ hζ q e y)
  · obtain ⟨y, hy⟩ := exists_nonunitary_cube F ζ hζ q
    exact ⟨cubeLift F ζ hζ q y, ne_of_lt hy⟩

def prescribedCenterCharacter : C F ζ hζ q →ₜ* ℂˣ where
  toFun := rawCenterValue F ζ hζ q
  map_one' := (prescribed_center_character F ζ hζ q).1
  map_mul' := (prescribed_center_character F ζ hζ q).2.1
  continuous_toFun := (prescribed_center_character F ζ hζ q).2.2.1

def actualHeisenberg :
    letI := finiteCubeClasses F ζ hζ q
    KPLocalStoneVonNeumann.LocalHeisenbergData (H F ζ hζ q) (D F q) := by
  letI := finiteCubeClasses F ζ hζ q
  refine {
    C := C F ζ hζ q
    central := le_rfl
    center_open := (actual_center_cube_normal_form F ζ hζ q).2.1
    π := π F ζ hζ q
    quotient_surjective := (actual_cube_quotient_pairing F ζ hζ q).2.1
    quotient_kernel := (actual_center_cube_normal_form F ζ hζ q).1
    ω := prescribedCenterCharacter F ζ hζ q
    character_kernel_open := (prescribed_center_character F ζ hζ q).2.2.2.1
    pairing := pairing F ζ hζ q
    alternating := (actual_cube_quotient_pairing F ζ hζ q).2.2.1
    perfect := (actual_cube_quotient_pairing F ζ hζ q).2.2.2.1
    commutator_mem := fun x y => (commutatorCenter F ζ hζ q x y).property
    commutator_pairing := ?_
    detects_commutation := (actual_cube_quotient_pairing F ζ hζ q).2.2.2.2.2.2.1 }
  intro x y
  let e := KPHilbert.B3 F ζ hζ (Sum.inr q)
    (coordinate F ζ hζ q x) (coordinate F ζ hζ q y)
  have he : (commutatorCenter F ζ hζ q x y) = centerInjection F ζ hζ q e := by
    apply Subtype.ext
    exact (actual_cube_quotient_pairing F ζ hζ q).2.2.2.2.2.1 x y
  change rawCenterValue F ζ hζ q (commutatorCenter F ζ hζ q x y) = _
  rw [he]
  rw [(actual_cube_quotient_pairing F ζ hζ q).2.2.2.2.2.2.2 x y]
  apply Units.ext
  have hv := (prescribed_center_character F ζ hζ q).2.2.2.2.1 e 1
  simpa [KPLocalPrincipalSeries.normPower, KPLocalPrincipalSeries.localAbs_one] using hv

theorem actual_heisenberg_and_polarization :
    letI := finiteCubeClasses F ζ hζ q
    (actualHeisenberg F ζ hζ q).C = C F ζ hζ q ∧
    (actualHeisenberg F ζ hζ q).π = π F ζ hζ q ∧
    (actualHeisenberg F ζ hζ q).ω = prescribedCenterCharacter F ζ hζ q ∧
    (∀ (e : rootsOfUnity 3 F) (y : (K F q)ˣ),
      ((actualHeisenberg F ζ hζ q).ω
        (centerInjection F ζ hζ q e * cubeLift F ζ hζ q y) : ℂ) =
      (ordinaryIota F ζ hζ e : ℂ) *
        KPLocalPrincipalSeries.normPower (K F q) (y ^ 3) (1 / 6)) ∧
    Nonempty (KPLocalStoneVonNeumann.Polarization (actualHeisenberg F ζ hζ q)) := by
  letI := finiteCubeClasses F ζ hζ q
  refine ⟨rfl, rfl, rfl, (prescribed_center_character F ζ hζ q).2.2.2.2.1, ?_⟩
  let T := actualHeisenberg F ζ hζ q
  obtain ⟨L, hL, _, ωL, hωL⟩ :=
    KPLocalPolarization.exists_continuous_maximal_polarization T.π
      T.quotient_surjective T.C T.quotient_kernel T.center_open T.pairing
      T.detects_commutation T.ω
  exact ⟨{ L := L, maximal := hL, ωL := ωL, extends_center := hωL }⟩

end
end DedekindZetaZeroFree.ActualFiniteTorus

end
