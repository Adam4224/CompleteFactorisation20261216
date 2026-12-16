module

public import BitGenusCMWordMaps

@[expose] public section

/-! Absolute simplicity of the polarized surface along the theta locus. A returning subgroup would have too many fixed points for a nonidentity curve map. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


open Projective HomRing
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
include ord reg

theorem no_flat : ¬ Flat D J := by
  rintro ⟨H,i,⟨n,hn,m⟩,y,t⟩
  let := residue_closed D.place.V
  let T := frame D J
  let ι := fun z : H => y + embed D J z.val
  have inj : Function.Injective ι := fun _ _ e => Subtype.ext (injective D J ord (add_left_cancel e))
  obtain ⟨U,hU,c⟩ := HomRing.select (D := T.model) T.finite_indices (Set.infinite_range_of_injective inj)
  choose a e using fun x : U => hU x.property
  let x := fun z : U => (a z).val
  let Y := fun z => y + embed D J (x z)
  have eq : Y = (Subtype.val : U → T.Surface) := funext e
  have iy : Function.Injective Y := eq.symm ▸ Subtype.val_injective
  have r : Set.range Y = U := by rw [eq,Subtype.range_val]
  have ix : Function.Injective x := fun z w l => iy (by unfold Y;rw [l])
  let := c.1.to_subtype
  let w : Fin 2049 ↪ U := Fin.valEmbedding.trans (Infinite.natEmbedding U)
  let S := Finset.univ.image (x ∘ w)
  obtain ⟨f,l,g,k,fin⟩ := congruence D J ord reg hn S
  let Z := fun z => y + embed D J (f (x z))
  have ne : ∃ z, Y z ≠ Z z := by
    by_contra! q
    apply Set.infinite_range_of_injective ix
    exact fin.subset (by
      rintro _ ⟨z,rfl⟩
      exact injective D J ord (add_left_cancel (q z).symm))
  obtain ⟨z,nz⟩ := ne
  have fw : Rect.Local T.model Y Z := local_translate D J l x y
  have bw : Rect.Local T.model Z Y := by
    have h : Y = (fun i => y + embed D J (f.symm (f (x i)))) :=
      funext fun i => by rw [f.symm_apply_apply]
    rw [h]
    exact local_translate D J g (fun i => f (x i)) y
  obtain ⟨j,hj⟩ := T.outside
  have sub (z) : T.thetaForm (T.model.vec (Y z)) = 0 := t _ (a z).property
  have sub' (z) : T.thetaForm (T.model.vec (Z z)) = 0 := t (f (x z)) (l.maps H m (x z) (a z).property)
  have fix (j) : Y (w j) = Z (w j) := by
    have p : f (x (w j)) = x (w j) := k _ (Finset.mem_image_of_mem (x ∘ w) (Finset.mem_univ j))
    unfold Y Z
    rw [p]
  have impossible := Rect.rigid T.regular (fun _ _ => T.upper) T.linear hj
    (show Curve T.model (Set.range Y) by rw [r];exact c) sub sub' fw bw nz w
    (iy.comp w.injective) fix
  exact (by decide : ¬2049 ≤ 2048) impossible

theorem intersections : ProperIntersections D J := (proper_iff D J ord).mpr (no_flat D J ord reg)
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.intersections
