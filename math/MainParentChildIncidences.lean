module

public import MainSelectedBand
public import FieldIncidences
public import FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. Identification of actual parent-to-child polynomial
occurrences with the complete weighted octave counted at the child root. -/
noncomputable section
namespace MainParentChildIncidences
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic MainSelectedBand
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def carrier (y M V Q r : ℕ) : Finset (ℕ×ℕ) :=
  ((range V) ×ˢ childDenominators V).filter (fun z =>
    let v := r*z.2-Q*z.1
    Q*z.1<r*z.2 ∧ M*V≤16*v ∧ 8*v≤M*V ∧ SmoothIntervals.smooth y v ∧ z.1.Coprime z.2)

theorem inBox {d q y M V Q r : ℕ} [Fact q.Prime] (s : ZMod q) (F : FieldIncidences.Form d)
    (k : (ℕ×ℕ)→Prop) (v : ℕ×ℕ) (hv : v∈FieldIncidences.incoming F
      ((carrier y M V Q r).filter k) q s.val) :
    v∈childBox q y M V Q r s ∧ k v ∧ q∣FieldIncidences.norm F v := by
  obtain ⟨mem,unit,sl,dvs⟩ := mem_filter.mp hv
  obtain ⟨mem,kept⟩ := mem_filter.mp mem
  obtain ⟨base,lo,height,width,smooth,primitive⟩ := mem_filter.mp mem
  have nz : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime v.2 q).mpr unit).ne_zero
  have eq : (v.1:ZMod q)*(v.2:ZMod q)⁻¹=s := ZMod.val_injective q sl
  refine ⟨mem_filter.mpr ⟨base,lo,height,width,smooth,primitive,?_⟩,kept,dvs⟩
  rw [←eq,mul_assoc,inv_mul_cancel₀ nz,mul_one]

def tapeForm {n : ℕ} (Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  sampledForm Q r f (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))

theorem onMark {n q Q r : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (xs : List (Option ℤ)) (len : xs.length=n+2) (mark : marked Q r f s xs) :
    tapeForm Q r f xs=sampledForm Q r f xs := by
  have h := ((FifthIncomingDebit.markSupport f s mark.1 len).mp mark).1
  unfold tapeForm
  rw [←h]

/-- For every fixed coefficient tape, count each actual parent slope and
each point carrying the requested child once. The mask may inspect the
realized form and all other labels. -/
def count {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (P : ℕ) (w : ℕ→ℝ)
    (keep : PointMask q) : MarkFunction q ℝ := fun Q r s xs =>
  let F := tapeForm Q r (fieldForm A Q r) xs
  let physical := (carrier (y N) (M N) (internalWidth N e) Q r).filter (fun v=>keep Q r s v xs)
  ∑l∈CompleteBandMoment.band P,∑t∈range l,w l*
    (FieldIncidences.X F physical (2^next N e θ) l t q s.val:ℝ)

theorem bounded {n e q : ℕ} [Fact q.Prime] {ω : ℝ} (ω0 : 0<ω)
    (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (P : ℕ) (w : ℕ→ℝ) (lo : 2^next N e θ≤P)
    (hi : 2*P≤2^e) (wt : ∀l∈CompleteBandMoment.band P,ω≤w l ∧ w l≤1)
    (keep : PointMask q) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) :
    count (e:=e) N θ A P w keep Q r s xs ≤
    selected (e:=e) N θ A ((Mode.octave P w lo hi wt : Mode e (next N e θ) ω ω0).ask) keep Q r s xs := by
  let F := tapeForm Q r (fieldForm A Q r) xs
  let k := fun v=>keep Q r s v xs
  let V := internalWidth N e
  let S := (carrier (y N) (M N) V Q r).filter k
  let o : Mode e (next N e θ) ω ω0 := .octave P w lo hi wt
  let num := fun v=>FifthChildPointCase.value q Q r (fieldForm A Q r) v (PhysicalFiniteSampler.decode (n+2) xs)
  let inc := FieldIncidences.incoming F S q s.val
  let g := fun v=>if k v then (test o.ask).read (num v) else 0
  have each (v : ℕ×ℕ) (hv : v∈inc) : v∈childBox q (y N) (M N) V Q r s ∧ k v ∧ q∣FieldIncidences.norm F v :=
    by
      simp only [inc,FieldIncidences.incoming,S,Finset.mem_filter] at hv
      obtain ⟨⟨base,kept⟩,unit,sl,dvs⟩ := hv
      simp only [carrier,Finset.mem_filter] at base
      obtain ⟨box,lt',lo',hi',sm',prim⟩ := base
      have nz : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime v.2 q).mpr unit).ne_zero
      have eq : (v.1:ZMod q)*(v.2:ZMod q)⁻¹=s := ZMod.val_injective q sl
      refine ⟨?_,kept,dvs⟩
      simp only [childBox,Finset.mem_filter]
      with_reducible refine ⟨box,lt',lo',hi',sm',prim,?_⟩
      rw [←eq,mul_assoc,inv_mul_cancel₀ nz,mul_one]
  have charge := FieldIncidences.incomingBand F S (CompleteBandMoment.band P) (2^next N e θ) q s.val w
    (fun l hl=>(mem_filter.mp hl).2.pos) (fun l hl=>ω0.le.trans (wt l hl).1)
  apply charge.trans
  calc
    (∑v∈inc,ScalarPopulations.marked (2^next N e θ) (CompleteBandMoment.band P) w (FieldIncidences.norm F v/q)) = ∑v∈inc,g v := by
      apply sum_congr rfl
      intro v hv
      have elems := each v (by with_reducible exact hv)
      obtain ⟨_,k0,dvs⟩ := elems
      have val : num v=FieldIncidences.norm F v/q :=
        Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr dvs)
      simp only [g,if_pos k0,val]
      rfl
    _ ≤ ∑v∈childBox q (y N) (M N) V Q r s,g v := by
      have subset : inc⊆childBox q (y N) (M N) V Q r s := by
        intro v hv
        with_reducible exact (each v hv).1
      apply sum_le_sum_of_subset_of_nonneg subset
      intro v _ _
      dsimp only [g]
      split
      · exact ((test o.ask).unit _).1
      · exact le_rfl
    _ = _ := rfl

end MainParentChildIncidences
#print axioms MainParentChildIncidences.bounded
