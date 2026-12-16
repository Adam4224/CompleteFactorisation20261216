module

public import LateInternalOctaveNormalization
public import LateInternalCountError
public import MainParentActualCandidates
public import MainParentChildExchange

@[expose] public section

/-! Astra 6.2. The rounded internal row counts the occurrences of a
child among its actual parent candidates. Both operands use the same
coefficient tape and the same terminal rational-prime guard. -/
noncomputable section
namespace LateInternalPhysicalIncidence

open Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule LateInternalGeometry
open MainParentChildIncidences FifthIncomingPublic
open LateInternalOctaveNormalization PhysicalPointTest
open scoped Classical BigOperators

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

def coefficient (k N e p : ℕ) : ℝ :=
  1/((p:ℝ)*ownReference k N e p)

theorem coefficientNonneg (k N e p : ℕ) : 0≤coefficient k N e p := by
  apply one_div_nonneg.mpr
  have anchor0 : 0≤LateInternalOctaveNormalization.anchor k N e p :=
    refNonneg (.ordinary (e:=cut k N e))
      ⌊LateInternalDenominator.edge k N e p (width k N e)⌋₊ 1
  have pop0 : 0≤population k N e p := by
    unfold population childReference
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg pop0 anchor0)

def occurrences {n : ℕ} (k N e : ℕ) (f : FieldIncidences.Form (n+2))
    (Q r : ℕ) (xs : List (Option ℤ)) (p s q t : ℕ) : ℝ :=
  let C : ℕ := @FieldIncidences.X (n+2) (tapeForm Q r f xs)
    (carrier (y N) (M N) (width k N e) Q r) (2^cut k N e) p s q t
  (C:ℝ)

def rawBand {n q : ℕ} (k N e P : ℕ) (f : FieldIncidences.Form (n+2))
    (Q r : ℕ) (t : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  ∑p∈CompleteBandMoment.band P, ∑s∈range p,
    coefficient k N e p*occurrences k N e f Q r xs p s q t.val

def band {n q : ℕ} (k N e P : ℕ) (f : FieldIncidences.Form (n+2))
    (Q r : ℕ) (t : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  if IsUnit (Q:ZMod N) then
    if none∈xs then 0 else rawBand k N e P f Q r t xs
  else 0

/-- Every inherited occurrence is counted by the actual unweighted octave
test of the divided child value. -/
theorem bounded {n q : ℕ} [Fact q.Prime] (k N e P : ℕ)
    (bot : 2^cut k N e≤P) (top : 2*P≤2^e) (f : FieldIncidences.Form (n+2))
    (Q r : ℕ) (t : ZMod q) (xs : List (Option ℤ)) :
    band k N e P f Q r t xs≤
      weight k N e P*LateInternalCountError.observed k N e (mode bot top).ask f Q r t xs := by
  by_cases uq : IsUnit (Q:ZMod N)
  · by_cases filled : none∈xs
    · simp only [band,LateInternalCountError.observed,LateInternalCountError.potential,
        if_pos uq,if_pos filled,mul_zero,le_rfl]
    simp only [band,LateInternalCountError.observed,LateInternalCountError.potential,
      if_pos uq,if_neg filled]
    let F := tapeForm Q r f xs
    let S := carrier (y N) (M N) (width k N e) Q r
    let W := CompleteBandMoment.band P
    let I := FieldIncidences.incoming F S q t.val
    let Y := 2^cut k N e
    let g := fun v => (test (mode bot top).ask).read
      (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))
    have hX : rawBand k N e P f Q r t xs≤weight k N e P*
        (∑p∈W,∑s∈range p, (1:ℝ)*(FieldIncidences.X F S Y p s q t.val:ℝ)) := by
      simp only [rawBand,mul_sum,one_mul]
      exact sum_le_sum (fun p hp => sum_le_sum (fun s _ =>
        mul_le_mul_of_nonneg_right (weightDominates (P:=P) hp)
          (Nat.cast_nonneg (FieldIncidences.X F S Y p s q t.val))))
    apply hX.trans
    apply mul_le_mul_of_nonneg_left _ (weightNonneg k N e P)
    have count := FieldIncidences.incomingBand F S W Y q t.val (fun _=>1)
      (fun p hp=>(mem_filter.mp hp).2.pos) (fun _ _=>zero_le_one)
    apply count.trans
    have each (v : ℕ×ℕ) (hv : v∈I) :
        v∈childBox q (y N) (M N) (width k N e) Q r t ∧ q∣FieldIncidences.norm F v := by
      simp only [I,FieldIncidences.incoming,Finset.mem_filter,S,carrier] at hv
      obtain ⟨⟨base,lt',lo',hi',sm',prim⟩,unit,sl,dvs⟩ := hv
      have nz : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime v.2 q).mpr unit).ne_zero
      have eq : ((v.1:ZMod q)*(v.2:ZMod q)⁻¹)=t := ZMod.val_injective q sl
      refine ⟨?_,dvs⟩
      simp only [childBox,Finset.mem_filter]
      with_reducible refine ⟨base,lt',lo',hi',sm',prim,?_⟩
      rw [←eq,mul_assoc,inv_mul_cancel₀ nz,mul_one]
    calc
      _ = ∑v∈I,g v := by
        apply sum_congr rfl
        intro v hv
        have val : FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)=
            FieldIncidences.norm F v/q :=
          Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr (each v hv).2)
        rw [show g v=(test (mode bot top).ask).read
           (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) from rfl,val]
        rfl
      _ ≤ ∑v∈childBox q (y N) (M N) (width k N e) Q r t,g v :=
        sum_le_sum_of_subset_of_nonneg (fun v hv=>(each v hv).1)
          (fun v _ _=>((test (mode bot top).ask).unit _).1)
      _ = _ := rfl
  · simp only [band,LateInternalCountError.observed,if_neg uq,mul_zero,le_rfl]

/-- The literal ordinary observed parent value is its candidate count on
every completed marked parent, with the terminal guard applied. -/
theorem candidates {n p : ℕ} [Fact p.Prime] (k N e : ℕ)
    (f : FieldIncidences.Form (n+2)) (Q : ℕ) (hQ : Q∈fieldPrimes (M N))
    (r : ℕ) (hr : r∈offsets (M N)) (s : ZMod p)
    (xs : List (Option ℤ)) (len : xs.length=n+2) (mp : marked Q r f s xs) :
    LateInternalCountError.observed k N e .ordinary f Q r s xs=
      if IsUnit (Q:ZMod N) then
        ((FieldIncidences.candidates (tapeForm Q r f xs)
          (carrier (y N) (M N) (width k N e) Q r) (2^cut k N e) p s.val).card:ℝ)
      else 0 := by
  by_cases uq : IsUnit (Q:ZMod N)
  · simp only [LateInternalCountError.observed,LateInternalCountError.potential,
      if_pos uq,if_neg mp.2.1]
    let V:=width k N e
    let S:=carrier (y N) (M N) V Q r
    let F:=tapeForm Q r f xs
    let P:=childBox p (y N) (M N) V Q r s
    let num:=fun v=>FifthChildPointCase.value p Q r f v (PhysicalFiniteSampler.decode (n+2) xs)
    let Y:=2^cut k N e
    have rt : FieldIncidences.isRoot F p s.val := by
      simpa only [F,onMark f s xs len mp] using mp.2.2
    have bx : P=FieldIncidences.incoming F S p s.val :=
      MainParentActualCandidates.box s F hQ hr rt
    have eq : P.filter (fun v=>SmoothIntervals.smooth Y (num v))=FieldIncidences.candidates F S Y p s.val := by
      ext v
      have val (dv : p∣FieldIncidences.norm F v) : num v=FieldIncidences.norm F v/p :=
        Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr dv)
      rw [bx]
      simp only [FieldIncidences.incoming,FieldIncidences.candidates,FieldIncidences.parents,mem_filter]
      constructor
      · rintro ⟨⟨mem,unit,sl,dv⟩,sm⟩
        exact ⟨⟨mem,unit,dv,val dv ▸ sm⟩,sl⟩
      · rintro ⟨⟨mem,unit,dv,sm⟩,sl⟩
        exact ⟨⟨mem,unit,sl,dv⟩,(val dv).symm ▸ sm⟩
    change (∑v∈P,if SmoothIntervals.smooth Y (num v) then (1:ℝ) else 0)=_
    rw [←sum_filter,eq]
    simp [F,S,Y,V]
  · simp only [LateInternalCountError.observed,if_neg uq]

theorem childMark {n p q : ℕ} [Fact q.Prime] (k N e : ℕ)
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (s : ZMod p) (t : ZMod q)
    (xs : List (Option ℤ)) (len : xs.length=n+2) (mp : marked Q r f s xs)
    (Qq : Q.Coprime q) (Nq : ¬q∣N) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (pos : 0<occurrences k N e f Q r xs p s.val q t.val) :
    marked Q r f t xs :=
  @MainParentChildExchange.completeChildMark n p q Q r N _ f
    (carrier (y N) (M N) (width k N e) Q r)
    (2^cut k N e) s t xs len mp Qq Nq anchor (Nat.cast_pos.mp pos)

end LateInternalPhysicalIncidence
