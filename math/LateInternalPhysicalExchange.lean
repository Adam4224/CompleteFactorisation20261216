module

public import LateInternalPhysicalIncidence
public import NativeLateMainAccepted

@[expose] public section

/-! Astra 6.2. Parent losses are summed across actual rounded main
octaves and exchanged for the incoming incidences on the same field
and coefficient tape. -/
noncomputable section
namespace LateInternalPhysicalExchange

open Filter Real Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainIncoming NativeLateMainSchedule LateInternalGeometry
open MainParentChildIncidences FifthIncomingPublic LateInternalPhysicalIncidence
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology

set_option maxHeartbeats 6500000
set_option maxRecDepth 19000

def children (k N e : ℕ) : Finset ℕ :=
  (pool k N).filter (fun q=>q≤2^cut k N e)

abbrev Child (k N e : ℕ) := {q : ℕ // q∈children k N e}

def Child.incoming {k N e : ℕ} (q : Child k N e) : Incoming k N :=
  ⟨q.val,(mem_filter.mp q.property).1⟩

theorem childData {k N e : ℕ} (q : Child k N e) :
    q.val.Prime ∧ 2^lower k N<q.val ∧ q.val≤2^cut k N e :=
  ⟨(incomingData q.incoming).1,(incomingData q.incoming).2.1,(mem_filter.mp q.property).2⟩

instance {k N e : ℕ} (q : Child k N e) : Fact q.val.Prime := ⟨(childData q).1⟩

instance {k N e : ℕ} (q : Child k N e) : NeZero q.val := ⟨(childData q).1.ne_zero⟩

abbrev Bad (k N : ℕ) := (q : Incoming k N)→ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop

def badNat {k N : ℕ} (e : ℕ) (bad : Bad k N)
    (Q r : ℕ) (xs : List (Option ℤ)) (q t : ℕ) : Prop :=
  if h : q∈children k N e then bad (Child.incoming ⟨q,h⟩) Q r (t:ZMod q) xs else False

def debt {k N n : ℕ} (e : ℕ) (bad : Bad k N) (f : FieldIncidences.Form (n+2))
    (Q r : ℕ) (xs : List (Option ℤ)) (p : ℕ) (s : ZMod p) : ℝ :=
  ∑q∈children k N e,∑t∈range q,if badNat e bad Q r xs q t then
    occurrences k N e f Q r xs p s.val q t else 0

def parentTotal {k N n : ℕ} (e P : ℕ) (bad : Bad k N)
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) : ℝ :=
  ∑p∈CompleteBandMoment.band P,∑s∈range p,
    if IsUnit (Q:ZMod N) ∧ marked Q r f (s:ZMod p) xs then
      coefficient k N e p*debt e bad f Q r xs p (s:ZMod p)
    else 0

def childTotal {k N n : ℕ} (e P : ℕ) (bad : Bad k N)
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) : ℝ :=
  ∑q : Child k N e,∑t : ZMod q.val,
    if marked Q r f t xs ∧ bad q.incoming Q r t xs then band k N e P f Q r t xs else 0

theorem residueSum (q : ℕ) [NeZero q] (g : ZMod q→ℝ) :
    (∑t∈range q,g (t:ZMod q))=∑s : ZMod q,g s := by
  refine sum_bij (s:=range q) (t:=univ) (f:=fun t => g (t:ZMod q)) (g:=g)
    (fun t _ => (t:ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _
    exact mem_univ _
  · intro a ha b hb eq
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)]
      using congrArg ZMod.val eq
  · intro s _
    exact ⟨s.val,mem_range.mpr (ZMod.val_lt s),ZMod.natCast_zmod_val s⟩
  · intros
    rfl

private theorem swapNested (P T : Finset ℕ) (U : ℕ→ℕ→ℕ→ℕ→ℝ) :
    (∑p∈P,∑s∈range p,∑q∈T,∑t∈range q,U p s q t)=
      ∑q∈T,∑t∈range q,∑p∈P,∑s∈range p,U p s q t := by
  calc
    _ = ∑p∈P,∑q∈T,∑s∈range p,∑t∈range q,U p s q t :=
      sum_congr rfl (fun _ _=>sum_comm)
    _ = ∑q∈T,∑p∈P,∑s∈range p,∑t∈range q,U p s q t := sum_comm
    _ = ∑q∈T,∑p∈P,∑t∈range q,∑s∈range p,U p s q t :=
      sum_congr rfl (fun _ _=>sum_congr rfl (fun _ _=>sum_comm))
    _ = _ := sum_congr rfl (fun _ _=>sum_comm)

private theorem finiteChildren {k N e : ℕ} (G : (q : Child k N e)→ZMod q.val→ℝ)
    (g : ℕ→ℕ→ℝ) (eq : ∀(q : Child k N e) (t : ZMod q.val),g q.val t.val=G q t) :
    (∑q∈children k N e,∑t∈range q,g q t)=∑q : Child k N e,∑t : ZMod q.val,G q t := by
  rw [show (univ : Finset (Child k N e))=(children k N e).attach
    from univ_eq_attach (children k N e)]
  rw [←sum_attach (children k N e) (fun q=>∑t∈range q,g q t)]
  apply sum_congr rfl
  intro q _
  rw [←residueSum]
  apply sum_congr rfl
  intro t ht
  have h:=eq q (t:ZMod q.val)
  rwa [ZMod.val_natCast_of_lt (mem_range.mp ht)] at h

/-- The native coefficient-normalized loss on one parent octave is
bounded pointwise by the native incoming sum on the child marks. -/
theorem exchange {k N n : ℕ} (e P : ℕ) (bad : Bad k N)
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (Qq : ∀q : Child k N e,Q.Coprime q.val) (Nq : ∀q : Child k N e,¬q.val∣N)
    (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ)) :
    parentTotal e P bad f Q r xs≤childTotal e P bad f Q r xs := by
  let W := CompleteBandMoment.band P
  let T := children k N e
  let U (p s q t : ℕ) : ℝ :=
    if IsUnit (Q:ZMod N) ∧ marked Q r f (s:ZMod p) xs then
      if badNat e bad Q r xs q t then
        coefficient k N e p*occurrences k N e f Q r xs p (s:ZMod p).val q t
      else 0
    else 0
  have left : parentTotal e P bad f Q r xs=∑p∈W,∑s∈range p,∑q∈T,∑t∈range q,U p s q t := by
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro s _
    by_cases m : IsUnit (Q:ZMod N) ∧ marked Q r f (s:ZMod p) xs
    · simp only [U,T,if_pos m,debt,mul_sum,mul_ite,mul_zero]
    · simp only [U,if_neg m,sum_const_zero]
  rw [left,swapNested]
  let G (q : Child k N e) (t : ZMod q.val) : ℝ :=
    ∑p∈W,∑s∈range p,U p s q.val t.val
  rw [finiteChildren G _ (fun _ _=>rfl)]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro t _
  have bt : badNat e bad Q r xs q.val t.val ↔ bad q.incoming Q r t xs := by
    simp only [badNat,dif_pos q.property,ZMod.natCast_zmod_val]
  have each (p : ℕ) (hp : p∈W) (s : ℕ) (hs : s∈range p) :
      U p s q.val t.val ≤
        if marked Q r f t xs ∧ bad q.incoming Q r t xs then
          if IsUnit (Q:ZMod N) then if none∈xs then 0 else
            coefficient k N e p*occurrences k N e f Q r xs p s q.val t.val
          else 0
        else 0 := by
    letI : NeZero p := ⟨(mem_filter.mp hp).2.ne_zero⟩
    have sl : (s:ZMod p).val=s := ZMod.val_natCast_of_lt (mem_range.mp hs)
    by_cases markedParent : IsUnit (Q:ZMod N) ∧ marked Q r f (s:ZMod p) xs
    · obtain ⟨uq,pm⟩:=markedParent
      by_cases b : bad q.incoming Q r t xs
      · by_cases tm : marked Q r f t xs
        · simp only [U,if_pos (And.intro uq pm),if_pos (bt.mpr b),if_pos (And.intro tm b),
            if_pos uq,if_neg tm.2.1,sl,le_rfl]
        · have z : occurrences k N e f Q r xs p (s:ZMod p).val q.val t.val=0 := by
            by_contra zn
            have pos : 0<occurrences k N e f Q r xs p (s:ZMod p).val q.val t.val :=
              lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm zn)
            exact tm (childMark k N e f Q r (s:ZMod p) t xs len pm (Qq q) (Nq q) anchor pos)
          simp only [U,if_pos (And.intro uq pm),if_pos (bt.mpr b),
            if_neg (fun h=>tm h.1 : ¬(marked Q r f t xs ∧ bad q.incoming Q r t xs)),z,mul_zero,le_rfl]
      · simp only [U,if_pos (And.intro uq pm),if_neg (fun h=>b (bt.mp h)),
          if_neg (fun h=>b h.2 : ¬(marked Q r f t xs ∧ bad q.incoming Q r t xs)),le_rfl]
    · simp only [U,if_neg markedParent]
      split
      · split
        · split
          · exact le_rfl
          · exact mul_nonneg (coefficientNonneg k N e p) (Nat.cast_nonneg _)
        · exact le_rfl
      · exact le_rfl
  apply (sum_le_sum (fun p hp => sum_le_sum (fun s hs=>each p hp s hs))).trans_eq
  by_cases m : marked Q r f t xs ∧ bad q.incoming Q r t xs
  · by_cases uq : IsUnit (Q:ZMod N)
    · simp only [if_pos m,if_pos uq,if_neg m.1.2.1,band,rawBand,W]
    · simp only [if_pos m,if_neg uq,band,sum_const_zero]
  · simp only [if_neg m,sum_const_zero]

/-- The support conditions for the exchange follow from the actual
rounded incoming root pool and the sampled base form. -/
theorem physical {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,
    Rough N → ∀ (n e P : ℕ) {B₂ : Polynomial (ZMod 2)}
    (A : BaseFamily N n (M N) B₂) (_large : 64≤N.size) (bad : Bad k N)
    (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀xs : List (Option ℤ),xs.length=n+2 →
    parentTotal e P bad (A.form Q r) Q r xs≤childTotal e P bad (A.form Q r) Q r xs := by
  filter_upwards [NativeLateMainRootTape.legalRoot late,
    NativeLateMainAccepted.singleIndex late 1 zero_lt_one] with N roots cap
  intro rough n e P B₂ A large bad Q r hQ hr xs len
  apply exchange e P bad (A.form Q r) Q r xs len
  · intro q
    have b := (roots q.incoming).2.2.1
    have p := fieldPrimeData hQ
    have l : q.val<Q := by dsimp only [Child.incoming] at b;omega
    exact ((childData q).1.coprime_iff_not_dvd.mpr (fun d =>
      l.ne (Nat.prime_dvd_prime_iff_eq (childData q).1 p.1 |>.mp d))).symm
  · intro q
    exact rough _ (childData q).1 (cap q.incoming large).1
  · exact (A.valid Q hQ r hr).2.2.2.1

end LateInternalPhysicalExchange
