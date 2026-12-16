module

public import AuxiliarySameFieldIncoming

@[expose] public section

/-! Astra 6.2. The fixed auxiliary root set and finite field law shared
by every auxiliary level. -/
noncomputable section
namespace AuxiliaryCleanTape
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy
open AuxiliaryChildDebit (Mask)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 4300000
set_option maxRecDepth 12500

def children (R : Row) (N : ℕ) :=
  (Ioc (alphabet mainD a N) (childCap R N)).filter Nat.Prime

abbrev Child (R : Row) (N : ℕ) := {q : ℕ // q∈children R N}

instance childPrime {R : Row} {N : ℕ} (q : Child R N) : Fact q.val.Prime :=
  ⟨(mem_filter.mp q.property).2⟩

instance childNz {R : Row} {N : ℕ} (q : Child R N) : NeZero q.val :=
  ⟨(childPrime q).out.ne_zero⟩

theorem childBounds {R : Row} {N : ℕ} (q : Child R N) :
    alphabet mainD a N≤q.val ∧ q.val≤childCap R N := by
  have h := mem_Ioc.mp (mem_filter.mp q.property).1
  exact ⟨h.1.le,h.2⟩

abbrev Status (R : Row) (N : ℕ) := (q : Child R N)→Mask q.val

def badNat {R : Row} {N : ℕ} (bad : Status R N) (Q r : ℕ) (xs : List (Option ℤ)) (q t : ℕ) : Prop :=
  if h:q∈children R N then bad ⟨q,h⟩ Q r (t:ZMod q) xs else False

def tapeMean (u : Sampler) (M n : ℕ) (g : ℕ→ℕ→List (Option ℤ)→ℝ) : ℝ :=
  originalMean M (fun Q r=>SamplerTransfer.vector u.mean n (g Q r))

theorem vectorMonoLength (u : Sampler) (d : ℕ) (f g : List (Option ℤ)→ℝ)
    (h : ∀xs, xs.length=d → f xs≤g xs) :
    SamplerTransfer.vector u.mean d f≤SamplerTransfer.vector u.mean d g := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => f (z::xs)))≤
      u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => g (z::xs)))
    exact u.mono _ _ (fun z => ih _ _ (fun xs hx => h (z::xs) (by simp [hx])))

theorem mono (u : Sampler) (M n : ℕ) {f g : ℕ→ℕ→List (Option ℤ)→ℝ}
    (h : ∀Q∈fieldPrimes M,∀r∈offsets M,∀xs, xs.length=n → f Q r xs≤g Q r xs) :
    tapeMean u M n f≤tapeMean u M n g :=
  originalMono _ _ _ (fun Q hQ r hr=>vectorMonoLength u n _ _ (h Q hQ r hr))

theorem sum (u : Sampler) (M n : ℕ) {ι : Type*} (J : Finset ι) (g : ι→ℕ→ℕ→List (Option ℤ)→ℝ) :
    tapeMean u M n (fun Q r xs=>∑i∈J,g i Q r xs)=∑i∈J,tapeMean u M n (g i) := by
  unfold tapeMean
  simp_rw [vectorSum,originalSum]

theorem add (u : Sampler) (M n : ℕ) (f g : ℕ→ℕ→List (Option ℤ)→ℝ) :
    tapeMean u M n (fun Q r xs=>f Q r xs+g Q r xs)=tapeMean u M n f+tapeMean u M n g := by
  simpa [Fintype.sum_bool,add_comm] using
    (sum u M n (univ : Finset Bool) (fun b=>if b then f else g))

theorem scale (u : Sampler) (M n : ℕ) (c : ℝ) (f : ℕ→ℕ→List (Option ℤ)→ℝ) :
    tapeMean u M n (fun Q r xs=>c*f Q r xs)=c*tapeMean u M n f := by
  unfold tapeMean
  simp_rw [vectorScale,originalScale]

theorem constantOnField (u : Sampler) (M n : ℕ) (f : ℕ→ℕ→ℝ) :
    tapeMean u M n (fun Q r _=>f Q r)=originalMean M f := by
  unfold tapeMean
  simp_rw [vectorConst]

theorem marked (u : Sampler) (M : ℕ) {n q : ℕ} [NeZero q]
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    tapeMean u M (n+2) (fun Q r xs=>∑s : ZMod q,if FifthIncomingPublic.marked Q r (f Q r) s xs then g Q r s xs else 0)
      =markedMean u M f g := rfl

theorem tapeEq {N n M : ℕ} (large : 64≤N.size) (f : ℕ→ℕ→List (Option ℤ)→ℝ) :
    tapeMean (AuxiliaryActualRootLaw.sampler N large) M n f=
      originalMean M (fun Q r=>DyadicCoefficientDraw.tape (noise N) N.size n (f Q r)) := by
  rfl

theorem avgOne {M : ℕ} (g : ℕ→ℕ→ℝ) :
    avg 1 M (fun Q t=>g Q t.1)=originalMean M g := by
  have eq (Q : ℕ) : labels 1 M Q=(offsets M)×ˢ(univ : Finset (ZMod 1)) := by
    unfold labels
    apply filter_true_of_mem
    intro t _
    have eq : ((t.1:ZMod 1)-(Q:ZMod 1)*t.2)=1 := Subsingleton.elim _ _
    rw [eq]
    exact isUnit_one
  unfold avg originalMean
  simp only [eq,sum_product,sum_const,card_univ,ZMod.card,nsmul_eq_mul,one_mul,Nat.cast_one,mul_one]

theorem rangeSum (q : ℕ) [NeZero q] (g : ZMod q→ℝ) :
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

theorem sumBad {R : Row} {N : ℕ} (bad : Status R N) (Q r : ℕ) (xs : List (Option ℤ))
    (X : ℕ→ℕ→ℝ) :
    (∑q∈children R N,∑t∈range q,if badNat bad Q r xs q t then X q t else 0)=
      ∑q : Child R N,∑t : ZMod q.val,if bad q Q r t xs then X q.val t.val else 0 := by
  rw [show (univ : Finset (Child R N))=(children R N).attach from Finset.univ_eq_attach _]
  rw [←sum_attach (children R N) (fun q=>∑t∈range q,if badNat bad Q r xs q t then X q t else 0)]
  apply sum_congr rfl
  intro q _
  rw [←rangeSum]
  apply sum_congr rfl
  intro t ht
  rw [ZMod.val_natCast_of_lt (mem_range.mp ht)]
  simp only [badNat,dif_pos q.property]

end AuxiliaryCleanTape
#print axioms AuxiliaryCleanTape.sumBad
