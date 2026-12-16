module

public import BitGenusCMRestrictedPair
public import BitGenusCMPairPower

@[expose] public section

/-! Matching the half-period in the Frobenius identity to the chosen
rational divisor. The multipliers separate into a row and a column. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)


private theorem shift_unique {G : Type} [AddCommGroup G] (T : Theta G)
    (f : G ≃+ G) (o t : G) (shift : ∀ x, f x ∈ T.S ↔ x+t ∈ T.S)
    (stable : ∀ x, f x + o ∈ T.S ↔ x+o ∈ T.S) : f.symm o + t = o := by
  let s := f.symm o
  apply sub_eq_zero.mp
  apply T.no_period
  intro x hx
  have e : f (x-t) ∈ T.S := (shift _).mpr (by rw [sub_add_cancel]; exact hx)
  rw [show x-(s+t-o) = x-t-s+o by abel,← stable,map_sub,show f s = o from f.apply_symm_apply _,
    sub_add_cancel]
  exact e

theorem rep_act (x : A J) :
    (surface D J).proj ((frobSim J D.choice).act (representative D J x)).val =
      points D.choice J (F J x) := by
  rw [points_F,← rep_proj,φ_proj]
  rfl

include reg in
theorem match_rows {m : J.1.ideal} {c : κ D.place.V} (hc : c ≠ 0)
    (e : ∀ z ∈ (surface D J).rational, (sectionData D J).value ((frobSim J D.choice).A z) =
      c * (red D.place.V (phase (half ((surface D J).ι m)) (-z)) *
        (sectionData D J).value (z + half ((surface D J).ι m))) ^ p)
    (x : A J) : ∃ v : Q (surface D J),
      (surface D J).proj (representative D J (F J x + offset D J ord)).val =
        (surface D J).proj ((frobSim J D.choice).act v).val ∧
      (surface D J).proj (v + (surface D J).hpoint m).val =
        (surface D J).proj (representative D J (x + offset D J ord)).val := by
  let L := surface D J
  let N := sectionData D J
  let S := frobSim J D.choice
  let r := representative D J
  let o := offset D J ord
  let s := (F J).symm o
  obtain ⟨t,ht⟩ := tame_two D J ord (L.half_period m)
  have shift (x : A J) : F J x ∈ support D J ↔ x+t ∈ support D J := by
    have a : L.proj (Φ D.choice (r x).val) = points D.choice J (F J x) := rep_act D J x
    have b : L.proj ((r x).val + half (L.ι m)) = points D.choice J (x+t) := by
      rw [map_add,rep_proj,map_add,ht]
    rw [support_iff D J a,support_iff D J b]
    exact S.zero_equiv (N := N) c hc (Fact.out : p.Prime).pos m e (r x).property
  have st : s+t = o := shift_unique (theta D J ord (intersections D J ord reg))
    (F J) o t shift (divisor_F D J ord)
  have h1 : L.proj (r (F J x + o)).val = L.proj (S.act (r (x+s))).val := by
    rw [rep_proj,rep_act,map_add (F J),show F J s = o from (F J).apply_symm_apply _]
  have h2 : L.proj (r (x+s) + L.hpoint m).val = L.proj (r (x+o)).val := by
    change L.proj ((r (x+s)).val + half (L.ι m)) = _
    rw [map_add,rep_proj,← ht,← map_add,add_assoc,st,rep_proj]
  exact ⟨_,h1,h2⟩

include reg in
theorem paired_F :
    ∃ k : A J → κ D.place.V, (∀ t, k t ≠ 0) ∧ ∀ x : A J, ∃ l : κ D.place.V, l ≠ 0 ∧
      ∀ t : A J, paired D J ord (F J t) (F J x) = l * k t * (paired D J ord t x)^p := by
  let L := surface D J
  let N := sectionData D J
  let S := frobSim J D.choice
  let r := representative D J
  let o := offset D J ord
  obtain ⟨m,c,hc,e⟩ := frobenius_values D J
  have cols (y : A J) : ∃ k : κ D.place.V, k ≠ 0 ∧
      ∀ z, N.pair (r (F J y)) z = k * N.pair (S.act (r y)) z :=
    N.pair_congr (prime_two D) ((rep_proj D J _).trans (rep_act D J y).symm)
  choose k hk col using cols
  refine ⟨k,hk,fun x => ?_⟩
  obtain ⟨z,h1,h2⟩ := match_rows D J ord reg hc (m := m) e x
  obtain ⟨u,hu,eu⟩ := N.pair_congr (prime_two D) h1
  obtain ⟨v,hv,ev⟩ := N.pair_congr (prime_two D) h2
  obtain ⟨w,hw,ew⟩ := S.pair_power N hc (m := m) e z
  refine ⟨u*w*v^p,mul_ne_zero (mul_ne_zero hu hw) (pow_ne_zero _ hv),fun y => ?_⟩
  change N.pair (r (F J y)) (r (F J x + o)) = _ * _ * N.pair (r y) (r (x+o)) ^ p
  rw [col,N.pair_comm,eu,ew,ev,N.pair_comm (r (x+o)),mul_pow]
  ring

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.paired_F
