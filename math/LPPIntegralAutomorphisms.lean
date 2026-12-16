module

public import LPPIntegralRootsOfUnity

@[expose] public section

/-! Astra 6.2. The exact automorphism denominator of the constructed
integral principal objects, as in LPP II, Proposition 8.2. -/
noncomputable section
namespace LPPIntegralAutomorphisms
open Polynomial LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedInvolution LPPDeligneFrobenius LPPDeligneTraceForm
open LPPIntegralClass LPPIntegralNormUnits LPPIntegralRootsOfUnity LPPQuarticRealSubfield
open scoped Polynomial
set_option maxHeartbeats 4600000
set_option maxRecDepth 11000
variable {p : ℕ} {a b : ℤ}

abbrev RootUnit (p : ℕ) (a b : ℤ) :=
  {u : (Order p a b)ˣ // ∃ n : ℕ,0<n ∧ u^n=1}

abbrev Automorphism (I : Lattice p a b) :=
  {e : I.ideal≃ₗ[ℤ]I.ideal //
    (∀ x,e (frobeniusI p a b I.ideal x)=frobeniusI p a b I.ideal (e x)) ∧
    ∀ x y : I.ideal,lambdaTrace (p:ℤ) a b I.beta (e x:CM p a b) (e y:CM p a b)=
      lambdaTrace (p:ℤ) a b I.beta (x:CM p a b) (y:CM p a b)}

def rootAction (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b) (u : RootUnit p a b) :
    Automorphism I := by
  let c := liftUnit u.1
  have stability : Stabilizes I c := (stable_iff_root_of_unity large box r1 I c).mpr ⟨u.1,rfl,u.2⟩
  exact ⟨equivOfScale I I c stability.1,scaledCommutes I I c stability.1,
    scaledPairing large box r1 I I c stability.1 stability.2⟩

theorem rootAction_value (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b)
    (u : RootUnit p a b) (x : I.ideal) :
    ((rootAction large box r1 I u).1 x:CM p a b)=(liftUnit u.1:CM p a b)*(x:CM p a b) := rfl

theorem rootAction_bijective (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b) :
    Function.Bijective (rootAction large box r1 I) := by
  constructor
  · intro u v e
    apply Subtype.ext
    apply liftUnit_injective
    apply Units.ext
    apply scaleActionUnique large box r1 I
    intro x
    have ex := congrArg (fun k : Automorphism I => (k.1 x:CM p a b)) e
    exact (rootAction_value large box r1 I u x).symm.trans
      (ex.trans (rootAction_value large box r1 I v x))
  · intro e
    obtain ⟨c,act,mem,scale⟩ := scaleActionOfIsometry large box r1 I I e.1 e.2.1 e.2.2
    have stability : Stabilizes I c := ⟨mem,scale⟩
    obtain ⟨u,cu,root⟩ := (stable_iff_root_of_unity large box r1 I c).mp stability
    let v : RootUnit p a b := ⟨u,root⟩
    refine ⟨v,?_⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    rw [rootAction_value,show liftUnit v.1=c from cu,act]

/-- The automorphism weight uses roots of unity in R itself. -/
def exactWeight (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b) :
    RootUnit p a b ≃ Automorphism I :=
  Equiv.ofBijective _ (rootAction_bijective large box r1 I)

theorem weight_card (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b) :
    Nat.card (Automorphism I)=Nat.card (RootUnit p a b) :=
  (Nat.card_congr (exactWeight large box r1 I)).symm

#print axioms exactWeight
#print axioms weight_card



theorem finiteRootUnits (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) : Finite (RootUnit p a b) := by
  let K := QuarticField p a b
  letI : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual large box r1⟩
  letI : Field K := AdjoinRoot.instField
  letI : NumberField K :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.of_basis
        (AdjoinRoot.powerBasis (LPPWeilRootPairing.monic p a b).ne_zero).basis }
  let e := quarticEquiv large box r1
  let g : Order p a b →+* K := e.symm.toRingEquiv.toRingHom.comp (includeInt (p:ℤ) a b)
  have gInj : Function.Injective g := e.symm.injective.comp (includeInjective (p:ℤ) a b)
  let S : Set K := {x : K | IsIntegral ℤ x ∧ ∀ f : K→+*ℂ, ‖f x‖≤1}
  haveI : Finite S := NumberField.Embeddings.finite_of_norm_le K ℂ 1
  have inS (u : RootUnit p a b) : g (u.1:Order p a b)∈S := by
    obtain ⟨n,hn,pow⟩ := u.2
    have gp : (g (u.1:Order p a b))^n=1 := by
      have eq := congrArg (fun v : (Order p a b)ˣ => g (v:Order p a b)) pow
      simpa only [Units.val_pow_eq_pow_val,Units.val_one,map_pow,map_one] using eq
    refine ⟨⟨X^n-C 1,monic_X_pow_sub_C 1 hn.ne',?_⟩,?_⟩
    · simp [gp]
    · intro f
      have m : (f (g (u.1:Order p a b)))^n=1 := by rw [←map_pow,gp,map_one]
      exact (Complex.norm_eq_one_of_pow_eq_one m hn.ne').le
  let emb (u : RootUnit p a b) : S := ⟨g (u.1:Order p a b),inS u⟩
  apply Finite.of_injective emb
  intro u v eq
  apply Subtype.ext
  apply Units.ext
  exact gInj (congrArg Subtype.val eq)

theorem finiteAutomorphisms (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I : Lattice p a b) :
    Finite (Automorphism I) := by
  haveI := finiteRootUnits large box r1
  exact Finite.of_injective _ (exactWeight large box r1 I).symm.injective

#print axioms finiteRootUnits
#print axioms finiteAutomorphisms
end LPPIntegralAutomorphisms
