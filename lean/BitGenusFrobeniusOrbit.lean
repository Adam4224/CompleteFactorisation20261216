module

public import BitGenusFrobeniusPoints

@[expose] public section

/-! Descent of isomorphisms. Two descended marked equations are in the
same native orbit exactly when a geometric affine-square map intertwines
the specified Frobenius actions. This keeps the rational twist. -/
noncomputable section
namespace BitGenusFrobeniusOrbit
open CantorRawQuinticOrbit CantorRawQuinticMass CantorPointCountField
open BitGenusAffineLang BitGenusFrobeniusPoints
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K L : Type*} [Field K] [Field L]

theorem map_compose (i : K →+* L) (m n : Move K) :
    moveMap i (compose m n) = compose (moveMap i m) (moveMap i n) := by
  simp [moveMap, compose]

theorem map_reverse (i : K →+* L) (m : Move K) :
    moveMap i (reverse m) = reverse (moveMap i m) := by
  simp [moveMap, reverse]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The change of coordinates from the second chart to the first commutes
with the two semilinear Frobenius maps. -/
def Intertwines (d e n : Move K) : Prop :=
  compose d (moveMap (frobenius K p) n) = compose n e

def Related (f : K[X]) (d : Move K) (g : K[X]) (e : Move K) : Prop :=
  ∃ n : Move K, transform n f = g ∧ Intertwines p d e n

variable {p}
variable {d e a m n : Move K}

theorem Intertwines.points (h : Intertwines p d e n) :
    Function.Semiconj (act n) (step p e) (step p d) := by
  intro P
  rw [step, step, power_act, ← act_compose, ← act_compose, h]

theorem Intertwines.comp (h : Intertwines p d e m) (k : Intertwines p e a n) :
    Intertwines p d a (compose m n) := by
  unfold Intertwines at *
  rw [map_compose, ← composeAssoc, h, composeAssoc, k, composeAssoc]

theorem Intertwines.rev (h : Intertwines p d e m) : Intertwines p e d (reverse m) := by
  unfold Intertwines at *
  have eq := congrArg (fun b => compose (reverse m) (compose b (reverse (moveMap (frobenius K p) m)))) h
  rw [composeAssoc, composeRight, identityRight, ← composeAssoc (reverse m) (compose m e),
    ← composeAssoc (reverse m) m, composeLeft, identityLeft] at eq
  rw [map_reverse, eq]

theorem Intertwines.of_lang (h : compose d (moveMap (frobenius K p) m) = m) :
    Intertwines p d identity m := by rw [Intertwines, h, identityRight]

theorem fixed_move (i : Base p →+* K) (m : Move K) :
    Intertwines p identity identity m ↔ ∃ u : Move (Base p), moveMap i u = m := by
  rw [Intertwines, identityLeft, identityRight]
  constructor
  · intro h
    have unit (x : Kˣ) (hx : (x : K)^p = x) : ∃ a : (Base p)ˣ, Units.map i.toMonoidHom a = x := by
      obtain ⟨y, hy⟩ := (fixed_iff i (Nat.card_zmod p) _).mp hx
      have nz : y ≠ 0 := by
        intro zero
        rw [zero, map_zero] at hy
        exact Units.ne_zero x hy.symm
      exact ⟨Units.mk0 y nz, Units.ext hy⟩
    obtain ⟨u,hu⟩ := unit m.1 (congrArg (fun r : Move K => (r.1 : K)) h)
    obtain ⟨v,hv⟩ := unit m.2.1 (congrArg (fun r : Move K => (r.2.1 : K)) h)
    obtain ⟨w,hw⟩ := (fixed_iff i (Nat.card_zmod p) m.2.2).mp
      (congrArg (fun r : Move K => r.2.2) h)
    exact ⟨(u,v,w), Prod.ext hu (Prod.ext hv hw)⟩
  · rintro ⟨u,rfl⟩
    have fx (x : Base p) : (i x)^p = i x := (fixed_iff i (Nat.card_zmod p) _).mpr ⟨x,rfl⟩
    exact Prod.ext (Units.ext (fx _)) (Prod.ext (Units.ext (fx _)) (fx _))

theorem orbit_iff (i : Base p →+* K) {f g : K[X]} {t s : Move K}
    {F G : (Base p)[X]} (ft : F.map i = transform t f) (gs : G.map i = transform s g)
    (dt : compose d (moveMap (frobenius K p) t) = t)
    (es : compose e (moveMap (frobenius K p) s) = s) :
    orbit F = orbit G ↔ Related p f d g e := by
  have ht := Intertwines.of_lang dt
  have hs := Intertwines.of_lang es
  constructor
  · intro same
    have mem : G ∈ orbit F := same.symm ▸ (memOrbit.mpr ⟨identity, transformIdentity G⟩ : G ∈ orbit G)
    obtain ⟨u,hu⟩ := memOrbit.mp mem
    have h := (fixed_move i (moveMap i u)).mpr ⟨u,rfl⟩
    refine ⟨_, ?_, (ht.comp h).comp hs.rev⟩
    rw [← transformCompose, ← transformCompose, ← ft, ← transformMap, hu, gs,
      transformCompose, composeRight, transformIdentity]
  · rintro ⟨n,hg,h⟩
    obtain ⟨u,hu⟩ := (fixed_move i _).mp ((ht.rev.comp h).comp hs)
    symm
    apply sameOrbit
    apply memOrbit.mpr
    refine ⟨u, Polynomial.map_injective i i.injective ?_⟩
    rw [transformMap, hu, ft, gs, transformCompose, ← composeAssoc t, ← composeAssoc t,
      composeRight, identityLeft, ← transformCompose, hg]

end BitGenusFrobeniusOrbit
set_option linter.hashCommand false in
#print axioms BitGenusFrobeniusOrbit.orbit_iff
