module

public import OriginalRational
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Pullback from every modular residue to the exact original
(r,s) sampling positions, with the inadmissible positions assigned zero. -/
open Finset RationalProjection OriginalRational
open scoped BigOperators
namespace RationalSampling

variable {U X Z : Type*}

noncomputable def liftCost [Fintype U] [DecidableEq Z] (embedding : U → Z) (cost : U → ℝ) (z : Z) :=
  ∑ u : U, if embedding u=z then cost u else 0

theorem onImage [Fintype U] [DecidableEq Z] (embedding : U → Z) (inj : Function.Injective embedding)
    (cost : U → ℝ) (u : U) : liftCost embedding cost (embedding u)=cost u := by
  classical
  simp [liftCost,inj.eq_iff]

theorem offImage [Fintype U] [DecidableEq Z] (embedding : U → Z) (cost : U → ℝ) (z : Z)
    (outside : ∀ u, embedding u≠z) : liftCost embedding cost z=0 := by
  simp [liftCost,outside]

theorem pullback [Fintype U] [DecidableEq Z] (embedding : U → Z) (cost : U → ℝ)
    (pos : ∀ u,0≤cost u) (s : Finset X) (map : X → Z) (inj : Set.InjOn map (s:Set X)) :
    (∑ x ∈ s, liftCost embedding cost (map x)) ≤ ∑ u : U, cost u := by
  classical
  unfold liftCost
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  by_cases found : ∃ x ∈ s, embedding u=map x
  · obtain ⟨x,hx,eq⟩ := found
    rw [sum_eq_single x]
    · simp [eq]
    · intro y hy diff
      rw [if_neg (fun e => diff (inj hy hx (e.symm.trans eq)))]
    · exact fun h => (h hx).elim
  · have off (x) (hx : x∈s) := fun e => found ⟨x,hx,e⟩
    rw [sum_eq_zero (fun x hx => if_neg (off x hx))]
    exact pos u

def code (Q q : ℕ) (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (t : ℕ × ZMod q) : ZMod Q × ZMod q :=
  ((t.1:ZMod Q)*(wQ:ZMod Q), ((t.1:ZMod q)-(Q:ZMod q)*t.2)*(wq:ZMod q))

theorem cancelUnit {A : Type*} [CommMonoid A] (u : Aˣ) {a b : A}
    (e : a*(u:A)=b*(u:A)) : a=b := by
  have h := congrArg (fun t : A => t*((u⁻¹:Aˣ):A)) e
  simpa only [mul_assoc,Units.mul_inv,mul_one] using h

theorem codeInjective (Q q : ℕ) [NeZero Q] (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ)
    (Qu : (ZMod q)ˣ) (qu : (Qu:ZMod q)=Q) (rs : Finset ℕ) (short : ∀ r ∈ rs, r<Q)
    (samples : Finset (ℕ × ZMod q)) (inRange : ∀ t ∈ samples, t.1 ∈ rs) :
    Set.InjOn (code Q q wQ wq) (samples:Set (ℕ × ZMod q)) := by
  rintro ⟨r,s⟩ h1 ⟨r',s'⟩ h2 e
  have hr : (r:ZMod Q)=(r':ZMod Q) := cancelUnit wQ (congrArg Prod.fst e)
  have es := congrArg ZMod.val hr
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (short _ (inRange _ h1)),
    Nat.mod_eq_of_lt (short _ (inRange _ h2))] at es
  change r=r' at es
  subst r'
  have e2 : (r:ZMod q)-(Q:ZMod q)*s = (r:ZMod q)-(Q:ZMod q)*s' :=
    cancelUnit wq (congrArg Prod.snd e)
  have qq : s*(Qu:ZMod q)=s'*(Qu:ZMod q) := by rw [qu,mul_comm s,mul_comm s']; exact sub_right_inj.mp e2
  rw [cancelUnit Qu qq]

noncomputable def residual (Q q : ℕ) [NeZero Q] (vs bs : Finset ℕ)
    (x : (ZMod Q)ˣ × (ZMod q)ˣ) : ℝ :=
  let key := fun z : ℕ × ℕ => coords Q q z.1 / coords Q q z.2
  hist (vs ×ˢ bs) key x - hist (vs ×ˢ bs) (fun z => (key z).2) x.2 / Fintype.card (ZMod Q)ˣ

def embed (Q q : ℕ) (x : (ZMod Q)ˣ × (ZMod q)ˣ) : ZMod Q × ZMod q := (x.1,x.2)

theorem embed_injective (Q q : ℕ) : Function.Injective (embed Q q) :=
  fun _ _ e => Prod.ext (Units.ext (congrArg Prod.fst e)) (Units.ext (congrArg Prod.snd e))

noncomputable def sampleCost (Q q : ℕ) [NeZero Q] [NeZero q] (vs bs : Finset ℕ)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (t : ℕ × ZMod q) :=
  liftCost (embed Q q) (fun x => (residual Q q vs bs x)^2) (code Q q wQ wq t)

theorem atUnit (Q q : ℕ) [NeZero Q] [NeZero q] (vs bs : Finset ℕ)
    (wQ : (ZMod Q)ˣ) (wq : (ZMod q)ˣ) (t : ℕ × ZMod q) (u : (ZMod Q)ˣ × (ZMod q)ˣ)
    (eu : code Q q wQ wq t = embed Q q u) : sampleCost Q q vs bs wQ wq t = (residual Q q vs bs u)^2 := by
  rw [sampleCost,eu,onImage _ (embed_injective _ _)]

theorem sampledEnergy (Q q : ℕ) [NeZero Q] [NeZero q] (vs bs : Finset ℕ)
    (wQ : (ZMod Q)ˣ) (wq Qu : (ZMod q)ˣ) (qu : (Qu:ZMod q)=Q) (rs : Finset ℕ)
    (short : ∀ r∈rs, r<Q) (samples : Finset (ℕ × ZMod q)) (inRange : ∀ t∈samples, t.1∈rs) :
    (∑ t ∈ samples, sampleCost Q q vs bs wQ wq t) ≤ energy q vs bs Q := by
  have h := pullback (embed Q q) (fun x => (residual Q q vs bs x)^2) (fun _ => sq_nonneg _)
    samples (code Q q wQ wq) (codeInjective Q q wQ wq Qu qu rs short samples inRange)
  refine h.trans_eq ?_
  rw [energy,dif_neg (NeZero.ne Q),markedEnergy,Fintype.sum_prod_type,sum_comm]
  rfl

end RationalSampling
#print axioms RationalSampling.sampledEnergy
#print axioms RationalSampling.atUnit
