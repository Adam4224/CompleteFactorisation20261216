module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import NativePrimeCharacterBound

@[expose] public section

/-! Astra 6.2. A proper finite unit subgroup admits a nonprincipal
Dirichlet character trivial on that subgroup. -/
noncomputable section
namespace NativeUnitSeparator
open CharacterPhases
open scoped DirectSum

theorem zmodEmbed (n : ℕ) (np : 0<n) :
    ∃ f : ZMod n →+ Additive ℂˣ, Function.Injective f := by
  let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp _ np.ne'
  let u : ℂˣ := (hζ.isUnit np.ne').unit
  have uh : IsPrimitiveRoot u n := hζ.isUnit_unit np.ne'
  let g := uh.zmodEquivZPowers
  let incl := MonoidHom.toAdditive (Subgroup.zpowers u).subtype
  exact ⟨incl.comp g.toAddMonoidHom, Subtype.val_injective.comp g.injective⟩

theorem finiteEscape {G : Type*} [CommGroup G] [Finite G] (g : G) (ng : g≠1) :
    ∃ f : G→*ℂˣ,f g≠1 := by
  classical
  let a : Additive G := g
  obtain ⟨ι,_,n,positive,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (Additive G)
  have existsCoordinate : ∃ i, e a i≠0 := by
    by_contra! h
    have eq : e a=0 := DFinsupp.ext h
    apply ng
    exact e.injective (eq.trans (map_zero e).symm)
  obtain ⟨i,hi⟩ := existsCoordinate
  obtain ⟨f,hf⟩ := zmodEmbed (n i) (lt_trans Nat.zero_lt_one (positive i))
  let em : Additive G →+ Additive ℂˣ :=
    f.comp ((DFinsupp.evalAddMonoidHom i).comp e.toAddMonoidHom)
  refine ⟨AddMonoidHom.toMultiplicative em,?_⟩
  intro eq
  change f (e a i)=0 at eq
  exact hi (hf (eq.trans (map_zero f).symm))

theorem character {m : ℕ} (mp : 0<m) (H : Subgroup (ZMod m)ˣ) (pr : H≠⊤) :
    ∃ χ : Character m, χ≠1 ∧ ∀ u : (ZMod m)ˣ, u∈H → χ (u:ZMod m)=1 := by
  classical
  letI : NeZero m := ⟨mp.ne'⟩
  have q : ∃ u, u ∉ H := by
    by_contra! h
    exact pr (eq_top_iff.mpr (fun u _ => h u))
  obtain ⟨u,hu⟩ := q
  let π := QuotientGroup.mk' H
  have noz : π u≠1 := fun h => hu ((QuotientGroup.eq_one_iff u).mp h)
  obtain ⟨f,hf⟩ := finiteEscape (π u) noz
  let χ : Character m := MulChar.ofUnitHom (f.comp π)
  have value (z : (ZMod m)ˣ) : χ (z:ZMod m)=(f (π z):ℂ) := MulChar.ofUnitHom_coe _ _
  refine ⟨χ,?_,?_⟩
  · intro e
    have r := value u
    rw [e,MulChar.one_apply_coe] at r
    exact hf (Units.ext r.symm)
  · intro z hz
    have t : π z=1 := (QuotientGroup.eq_one_iff z).mpr hz
    rw [value,t,map_one,Units.val_one]

end NativeUnitSeparator
